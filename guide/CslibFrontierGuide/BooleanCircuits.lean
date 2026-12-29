/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import CslibFrontier.Computability.Circuit.Boolean.ShannonSynthesis

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Boolean Circuits" =>
%%%
tag := "boolean-circuits"
%%%

A program runs for a while and may repeat its steps. A _Boolean circuit_ is simpler: a fixed network
of small gates, each of which combines one or two bits into a new one. The inputs go in at one end,
and the answer comes out at the other.

Because circuits are so simple, we can ask precise questions about them. How many gates does a
function need? Are there functions that need very many? This chapter shows how to build a circuit in
Lean and prove what it computes, and then proves that some functions have no small circuits. The
basics of Lean are enough to follow it.

```
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import CslibFrontier.Computability.Circuit.Boolean.ShannonSynthesis

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
```

```lean -show
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
```

# Gates and Circuits
%%%
tag := "circuits-gates"
%%%

Our circuits have gates for AND, OR and NOT, and gates without inputs for the constants `true` and
`false`. A circuit is a list of gates in order. Each gate says what it does and where its arguments
come from: from an input, or from the result of an earlier gate. Since a gate can only use earlier
ones, there are no loops. The result of a gate can be used many times.

Our first circuit computes the _exclusive or_ of two bits, which is `true` if exactly one of them is
`true`. That means at least one of them is `true`, but not both. We start with an empty list, and
`|>.gate` adds a gate at the end:

```lean
def xorCircuit : Circuit signature 2 1 where
  size := 4
  program := (.empty : Program signature 2 0)
    -- Gate 0: is at least one input `true`?
    |>.gate ⟨.or, ![.input 0, .input 1]⟩
    -- Gate 1: are both inputs `true`?
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    -- Gate 2: are they not both `true`?
    |>.gate ⟨.not, ![.gate 1]⟩
    -- Gate 3: at least one, but not both.
    |>.gate ⟨.and, ![.gate 0, .gate 2]⟩
  outputs := ![.gate 3]
```

In the type `Circuit signature 2 1`, the numbers say that there are two inputs and one output, and
{name}`Cslib.Circuits.Boolean.signature` is the list of allowed gates. The meaning of the gates is a
separate object, {name}`Cslib.Circuits.Boolean.interpretation`. We pass it to {name}`Circuit.eval`
to run the circuit:

```lean
example : xorCircuit.eval interpretation ![true, false] =
    ![true] := by decide

example : xorCircuit.eval interpretation ![true, true] =
    ![false] := by decide
```

A few tests are not a proof. {name}`Circuit.Computes` says that a circuit gives the right answer on
every input. A circuit can have several outputs, so its answer is a list of bits, and
{name}`Cslib.Circuits.single` turns a function with one answer into this form. In Lean, `^^` is the
exclusive or of two bits. There are only four inputs, so `decide` can check them all:

```lean
theorem xorCircuit_computes :
    xorCircuit.Computes interpretation
      (single fun x => x 0 ^^ x 1) := by
  unfold Circuit.Computes
  decide
```

# Size and Depth
%%%
tag := "circuits-size-depth"
%%%

There are two ways to measure a circuit. Its _size_ is the number of gates. Its _depth_ is the
largest number of gates on a path from an input or a constant to an output. If all gates work at the
same time and each needs one step, the depth is the time until the answer is ready.

The size is the first field of a circuit, and Lean checks that it fits the list of gates. The
exclusive or has four gates, and its longest path goes through gates 1, 2 and 3:

```lean
example : xorCircuit.size = 4 := rfl

example : xorCircuit.depth = 3 := by decide
```

Two circuits for the same function can have the same size and different depths. Here are two ways to
find out if four bits are all `true`. The first adds one bit at a time, and the second works on two
pairs at the same time:

```lean
def andChain : Circuit signature 4 1 where
  size := 3
  program := (.empty : Program signature 4 0)
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    |>.gate ⟨.and, ![.gate 0, .input 2]⟩
    |>.gate ⟨.and, ![.gate 1, .input 3]⟩
  outputs := ![.gate 2]

def andTree : Circuit signature 4 1 where
  size := 3
  program := (.empty : Program signature 4 0)
    |>.gate ⟨.and, ![.input 0, .input 1]⟩
    |>.gate ⟨.and, ![.input 2, .input 3]⟩
    |>.gate ⟨.and, ![.gate 0, .gate 1]⟩
  outputs := ![.gate 2]

example : andChain.eval interpretation =
    andTree.eval interpretation := by decide

example : andChain.size = 3 ∧ andTree.size = 3 := by decide

example : andChain.depth = 3 ∧ andTree.depth = 2 := by decide
```

With more bits the difference grows: for `2 ^ k` bits, a chain has depth `2 ^ k - 1`, and a tree has
depth `k`.

Size also measures how hard a function is. The {name}`complexity` of a function is the size of its
smallest circuit. It always exists, because every function on `n` bits has a circuit: for each input
where the answer is `true`, test if this is the input, and combine the tests with OR gates. To show
that the complexity is at most some number, it is enough to give a circuit:

```lean
example : complexity interpretation
    (single fun x : Fin 2 → Bool => x 0 ^^ x 1) ≤ 4 :=
  (complexity_le_of_computes xorCircuit xorCircuit_computes).trans_eq
    rfl
```

A bound in the other direction is much harder, because it speaks about all circuits, including very
clever ones. The library has one for `parity n`, which is the exclusive or of `n` bits. It is `true`
if the number of `true` bits is odd:

```lean
example (n : ℕ) :
    3 * (n - 1) ≤
      complexity interpretation (single (parity n)) :=
  three_mul_le_complexity_parity n
```

This already holds if only the AND and OR gates are counted
({name}`three_mul_le_cost_of_computes_parity`). Our circuit has three of them for `n = 2`, so in
that count, nobody can do better.

# Most Functions Are Hard
%%%
tag := "circuits-counting"
%%%

The bound for parity grows only as fast as `n`. Are there functions that need many more gates? In
1949, Claude Shannon found a surprisingly short answer: there are more functions than small
circuits, so some functions have no small circuit.

First we count the functions. There are `2 ^ n` inputs of length `n`, and a function can choose
`true` or `false` for each of them. The library writes {name}`BooleanFunction` `n` for these
functions:

```lean
example (n : ℕ) :
    Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n := by simp
```

This number is huge. For `n = 16`, it has almost twenty thousand digits.

Then we count the functions with small circuits. A circuit is a list of gates, and there are only a
few choices for each gate: what it does, and where its one or two arguments come from. The set
{name}`Cslib.Circuits.Boolean.computableFunctions` `n s` contains the functions on `n` bits that
have a circuit with at most `s` gates. The library shows that for `s = 2 ^ n / (5 * n)`, it has at
most `2 ^ (2 ^ n / 4)` elements. In Lean, `/` on natural numbers rounds down:

```lean
example {n : ℕ} (hn : 16 ≤ n) :
    (computableFunctions n (2 ^ n / (5 * n))).ncard ≤
      2 ^ (2 ^ n / 4) :=
  card_computableFunctions_two_pow_div_five_mul_le hn
```

This is less than the number of all functions, so some function is missing from the set. That
function needs more gates:

```lean
theorem exists_function_without_small_circuit {n : ℕ}
    (hn : 16 ≤ n) :
    ∃ f : BooleanFunction n,
      2 ^ n / (5 * n) < complexity interpretation (single f) := by
  -- Suppose every function had a small circuit.
  by_contra! h
  have hall : computableFunctions n (2 ^ n / (5 * n)) = Set.univ :=
    Set.eq_univ_of_forall fun f => complexity_le_iff.mp (h f)
  -- Then the bound above would hold for the number of all functions.
  have hcard := card_computableFunctions_two_pow_div_five_mul_le hn
  rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  -- But there are more functions than that.
  have hlt : 2 ^ (2 ^ n / 4) < 2 ^ 2 ^ n :=
    Nat.pow_lt_pow_right one_lt_two
      (Nat.div_lt_self (by positivity) (by norm_num))
  simp at hcard
  omega
```

In fact the small circuits reach only a tiny part of all functions, so most functions are hard. A
more careful count removes the factor `5` for large `n`:

```lean
example : ∃ N : ℕ, ∀ n ≥ N, ∃ f : BooleanFunction n,
    ∀ c : Circuit signature n 1,
      c.Computes interpretation (single f) →
        2 ^ n / (n : ℝ) < (c.size : ℝ) :=
  Boolean.Shannon.exists_hard_function
```

This is close to the worst that can happen. No function on `n ≥ 16` bits needs more than
`27 * 2 ^ n / n` gates:

```lean
example {n : ℕ} (hn : 16 ≤ n) (f : BooleanFunction n) :
    ∃ c : Circuit signature n 1,
      c.Computes interpretation (single f) ∧
      c.size ≤ 27 * 2 ^ n / n :=
  ShannonSynthesis.exists_circuit hn f
```

For large `n`, the factor `27` can be replaced by any number above `1`
({name}`Cslib.Circuits.Boolean.Lupanov.complexity_le`).

The counting argument has a strange side. It proves that hard functions are everywhere, but it does
not name one. For the functions that we care about, such as the problems in the chapter
{ref "np-completeness"}[NP-Completeness], nobody has been able to prove such a strong bound. Finding
hard functions that can be described easily is one of the big open questions about circuits.
