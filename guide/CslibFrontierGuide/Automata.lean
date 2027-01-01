/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.Automata.AFA

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Finite Automata" =>
%%%
tag := "finite-automata"
%%%

Can alternation turn an automaton with `n` states into one with about `log₂ n`
states? For a reversed language, yes. A deterministic finite automaton (DFA)
with `n` states gives a special alternating finite automaton (s-AFA) with
`⌈log₂ n⌉ + 1` states. In the other direction, an AFA with `k` states gives
a DFA for the reversed language with at most `2 ^ k` states.

The reversal is essential. A DFA carries one state from left to right. An AFA
state instead asks a Boolean question about the vector of answers on the
remaining suffix. Reading the word backwards makes that whole vector evolve
deterministically.

```lean -show
open Cslib.Automata
```

# How many states does alternation save under reversal?
%%%
tag := "automata-alternation-reversal"
%%%

Let `A` have state type `σ`. Its answer vector is a set of states, so there are
at most `2 ^ Fintype.card σ` possible vectors. The DFA
{name}`Cslib.Automata.AFA.reverseDFA` uses those sets as its states. Its
language is exactly the reversal of `A.accepts`.

```lean
example {α σ : Type} [Fintype σ] (A : AFA α σ) :
    A.accepts.reverse.stateComplexity ≤ 2 ^ Fintype.card σ :=
  A.stateComplexity_reverse_accepts_le
```

Conversely, encode each state of a DFA `M` by `k` bits. One AFA state computes
each bit of the next encoded DFA state. An extra start state reports whether
that encoded state is accepting. Taking `k = ⌈log₂ n⌉` supplies enough bit
strings for all `n` DFA states.

```lean
example {α σ : Type} [Fintype σ] (M : DFA α σ) :
    ∃ A : AFA α (Option (Fin (Nat.clog 2 (Fintype.card σ)))),
      A.IsSAFA ∧ A.accepts = M.accepts.reverse :=
  Cslib.ForMathlib.DFA.exists_isSAFA_clog M
```

This is a state-count theorem, not a running-time claim. The arbitrary Boolean
transition functions of an AFA are not charged for their description size, and
the reverse construction {name}`Cslib.ForMathlib.DFA.reverseAFA` is
noncomputable. The conclusion is that an automaton exists with the stated
number of states. It is not a certified minimization algorithm.

All finite-state AFA still accept regular languages
({name}`Cslib.Automata.AFA.isRegular_accepts`). Alternation changes how
succinctly a language is described here, not which languages are recognizable.

# Why does the extra start state matter?
%%%
tag := "automata-extra-start-state"
%%%

The `+ 1` cannot simply be erased from both sides of the comparison. Fix a
letter `a`. The one-state s-AFA {name}`Cslib.Automata.AFA.startsWith` accepts
the words that start with `a`. After reversal, the language consists of words
that end with `a`, and its DFA state complexity is at least two.

```lean
example {α : Type} (a : α) :
    2 ≤ (AFA.startsWith a).accepts.reverse.stateComplexity :=
  AFA.two_le_stateComplexity_reverse_startsWith a
```

This is the boundary case `k = 0`: the s-AFA has `k + 1 = 1` state, while
`2 ^ k = 1` DFA state does not suffice for the reversal. It refutes the printed
converse of Yu's Theorem 2.14 at this boundary and the matching lower-bound
claim in Theorem 4.10. What survives is the upper bound proved above and the
weaker lower bound obtained from the `2 ^ (k + 1)` vector construction.

The [source-checked reversal record][afa-reversal] traces the definitions,
hypotheses and accepted part of the cited result. The
[minimum-state record][safa-min-states] separates the proved upper bound from
the refuted printed lower bound.

[afa-reversal]: ../viz/results.html#r=afa-reversal-dfa
[safa-min-states]: ../viz/results.html#r=safa-min-states
