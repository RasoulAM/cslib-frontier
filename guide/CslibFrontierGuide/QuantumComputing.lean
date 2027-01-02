/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Algorithms.Quantum.OrderToFactor
import CslibFrontier.Algorithms.Quantum.Shor
import CslibFrontier.Algorithms.Quantum.ShorDecision
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLogDecision
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Teleportation
import CslibFrontier.Computability.Complexity.Classes.BQP
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SearchBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Simon
import CslibFrontier.Computability.Complexity.Classes.PostBQP
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Quantum Computing" =>
%%%
tag := "quantum-computing"
%%%

A quantum computer gives random answers, like a program that flips coins. But it combines its
possible outcomes in a way that no coin flips can: two ways to reach the same outcome can cancel
each other, so that the outcome never happens. Quantum algorithms are designed so that the wrong
answers cancel.

This chapter introduces quantum states, gates and circuits, and an algorithm that needs fewer looks
at its input than any deterministic one. It ends with the class `BQP` of problems that quantum
computers can solve in polynomial time, Shor's algorithm for factoring integers, and the limits of
Grover search. No knowledge of physics is needed. We use vectors and matrices of complex numbers,
and the bit strings and distributions from the chapter {ref "bit-strings-and-probability"}[Bit Strings and Probability].

```
import CslibFrontier.Algorithms.Quantum.ShorDecision
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLogDecision
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Complexity.Classes.BQP
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.QMA.MA
import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover

open Cslib Cslib.Quantum Cslib.QueryComplexity Cslib.BitString
```

```lean -show
open Cslib Cslib.Quantum Cslib.QueryComplexity Cslib.BitString
```

# Qubits and Measurement
%%%
tag := "quantum-qubits"
%%%

A register of `n` ordinary bits holds one string. A register of `n` quantum bits, or _qubits_, holds
a vector with one complex number for each of the `2 ^ n` strings. In the library this is
{name}`Qubits` `n`. The number `ψ.ofLp y` that the vector `ψ` has at the string `y` is the
_amplitude_ of `y`. A _state_ of the register is a vector of length one.

The simplest states are the _basis states_. The state {name}`ket` `x`, written `|x⟩` in textbooks,
has amplitude `1` at `x` and `0` everywhere else:

```lean
example (n : ℕ) (x y : Fin n → Bool) :
    (ket x).ofLp y = if y = x then 1 else 0 :=
  ket_apply x y
```

We cannot look at the amplitudes directly. We can only _measure_ the register, which gives a random
string: `y` comes out with probability `‖ψ.ofLp y‖ ^ 2`, the squared absolute value of its
amplitude. These probabilities add up to `1` because the state has length one:

```lean
example (n : ℕ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    ∑ y, ‖ψ.ofLp y‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
```

So a measurement is a probability distribution on strings, a {name}`PMF`. The library calls it
{name}`Cslib.Quantum.measure`. It takes the state and a proof that its length is one. Measuring a
basis state always gives its string:

```lean
example (n : ℕ) (x : Fin n → Bool) :
    Quantum.measure (ket x) (norm_ket x) x = 1 := by
  simp
```

# Gates and Circuits
%%%
tag := "quantum-gates"
%%%

A computation changes the state in small steps, called _gates_. A {name}`Gate` `k` is a matrix that
acts on `k` qubits. It has to be _unitary_, which means that it keeps the length of every vector, so
that states stay states. In particular every gate can be undone.

Ordinary reversible operations on bits are gates. {name}`Gate.not` flips a bit, and
{name}`Gate.cnot`, the _controlled NOT_, flips its second bit exactly when the first one is `true`.
The _Hadamard gate_ {name}`Gate.hadamard` has no ordinary counterpart. All its entries are
`1 / √2`, except that the one from `true` to `true` has a minus sign:

```lean
example (y x : Fin 1 → Bool) :
    Gate.hadamard.val y x =
      (if y 0 && x 0 then -1 else 1) * ((√2)⁻¹ : ℝ) :=
  Gate.hadamard_apply y x
```

A {name}`PlacedGate` `n` is a gate together with the qubits it acts on, in order, inside a register
of `n` qubits. The other qubits are left alone. A {name}`Circuit` `n` is a list of placed gates,
applied from first to last. Here is the Hadamard gate on the only qubit of a register:

```lean
noncomputable def h₀ : PlacedGate 1 :=
  ⟨1, Gate.hadamard, ⟨![0], by decide⟩⟩
```

A gate has to act on different qubits, so the list of qubits `![0]` comes with a proof that no qubit
appears twice. Here `by decide` finds it.

{name}`Circuit.run` `C x` is the final state of the circuit `C` when it starts in `ket x`, and
{name}`Circuit.measure` `C x` is the result of measuring that state. With one Hadamard gate, the
amplitudes of `false` and `true` are both `1 / √2`, so we get a fair coin:

```lean
example (y : Fin 1 → Bool) :
    Circuit.measure [h₀] ![false] y = 1 / 2 := by
  simp [Circuit.run, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply, h₀, Gate.hadamard_apply]
```

What happens with two Hadamard gates? If the first one were an ordinary coin flip, its result would
be random, and nothing done to a random bit could tell us how the register started. But two Hadamard
gates bring back the state from the beginning:

```lean
theorem hadamard_twice (x : Fin 1 → Bool) :
    Circuit.run [h₀, h₀] x = ket x := by
  -- Both gates act on the same qubit, so their matrices multiply.
  simp only [Circuit.run, Circuit.eval_cons, Circuit.eval_nil,
    PlacedGate.eval, ← unitaryEquiv_mul, PlacedGate.matrix, h₀,
    ← map_mul]
  -- The Hadamard matrix is its own inverse.
  rw [Gate.hadamard_mul_self, map_one, unitaryEquiv_one]
```

To see why, start with `false`. After the first gate, both amplitudes are `1 / √2`. The second gate
can reach `true` in two ways: from `false`, which contributes `1 / 2`, and from `true`, which
contributes `-1 / 2` because of the minus sign. They cancel, so `true` never comes out. For `false`,
the two contributions are both `1 / 2` and add up to `1`. This is called _interference_.
Probabilities cannot do this, because they are never negative.

# An Entangled Pair
%%%
tag := "quantum-entanglement"
%%%

With two qubits, there is another surprise. Put a Hadamard gate on qubit `0`, and then a controlled
NOT that flips qubit `1` if qubit `0` is `true`:

```lean
noncomputable def bellPair : Circuit 2 :=
  [⟨1, Gate.hadamard, ⟨![0], by decide⟩⟩,
   ⟨2, Gate.cnot, ⟨![0, 1], by decide⟩⟩]
```

The first gate gives `00` and `10` the amplitude `1 / √2`. The second one turns `10` into `11`. So
the final state has amplitude `1 / √2` at the two strings with equal bits, and `0` at the others:

```lean
theorem bellPair_amplitude (y : Fin 2 → Bool) :
    (Circuit.run bellPair ![false, false]).ofLp y =
      if y 0 = y 1 then ((√2)⁻¹ : ℝ) else 0 := by
  simp only [Circuit.run, bellPair, Circuit.eval_cons,
    Circuit.eval_nil]
  -- The controlled NOT only moves amplitudes between strings.
  rw [PlacedGate.eval_apply_of_involutive
    (f := fun x => Function.update x 1 (x 1 ^^ x 0))]
  · -- What remains is the Hadamard gate on qubit `0`.
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    rcases h0 : y 0 <;> rcases y 1 <;>
      simp [Gate.hadamard_apply, Fin.forall_fin_two, h0]
  · -- Flipping twice changes nothing.
    intro x
    funext i
    fin_cases i <;> simp
  · -- On basis states, the gate flips bit `1` if bit `0` is `true`.
    intro x
    simp only [Gate.cnot, Gate.ofInvolutive,
      PlacedGate.eval_ofPerm_ket]
    congr 1 with j : 1
    fin_cases j
    · exact splitEquiv_symm_apply_wire ⟨![0, 1], _⟩ _ _ 0
    · exact splitEquiv_symm_apply_wire ⟨![0, 1], _⟩ _ _ 1
```

Squaring the amplitudes gives the probabilities. The result is `00` or `11`, each with probability
`1 / 2`:

```lean
example (y : Fin 2 → Bool) :
    Circuit.measure bellPair ![false, false] y =
      if y 0 = y 1 then 1 / 2 else 0 := by
  rw [Circuit.measure_apply, bellPair_amplitude]
  split_ifs <;> simp
```

Each qubit alone looks like a fair coin, but the two results always agree. This state is called a
_Bell pair_, and its qubits are _entangled_: the state cannot be described by giving one state for
each qubit. If it could, the amplitude of a string would be a product of one number for each bit.
The proof looks at three strings. The amplitude of `01` is `0`, so one of its two factors is `0`.
But one of these factors also appears in the amplitude of `00`, the other one in that of `11`, and
neither of those is `0`:

```lean
example : ¬∃ a b : Bool → ℂ, ∀ y : Fin 2 → Bool,
    (Circuit.run bellPair ![false, false]).ofLp y =
      a (y 0) * b (y 1) := by
  rintro ⟨a, b, h⟩
  have h00 := h ![false, false]
  have h11 := h ![true, true]
  have h01 := h ![false, true]
  simp [bellPair_amplitude] at h00 h11 h01
  rcases h01 with ha | hb
  · simp [ha] at h00
  · simp [hb] at h11
```

Entangled pairs are a resource. With one pair and two ordinary bits, for example, the state of a
qubit can be sent to someone else. This is _teleportation_, and the library proves it correct in
the module [`Teleportation`][teleportation].

# Asking Fewer Questions
%%%
tag := "quantum-queries"
%%%

Interference can save work. In the _Deutsch–Jozsa problem_, the input is a long string `x` of
`N = 2 ^ n` bits, with `n` at least `1`. We are promised that `x` is either _constant_, with all
bits equal, or _balanced_, with exactly as many `true` bits as `false` ones, and we want to know
which. The library writes {name}`IsBalanced` `x` for the second case:

```lean
example : IsBalanced ![false, true, true, false] := by decide

example : ¬IsBalanced ![true, true, true, true] := by decide
```

The cost is the number of _queries_, which are looks at single bits of `x`. A deterministic
algorithm may see `2 ^ (n - 1)` equal bits, which is half of the input, and still not know the
answer. So it needs one query more than that in the worst case.

A quantum algorithm can make a query for all positions at once. Its register holds a position `i`
and a control bit, and a query multiplies the amplitude by `-1` if the control bit and `x i` are
both `true`. This is {name}`phaseOracle` `x`. We number the positions by the strings of `n` bits, so
that a position is stored in `n` qubits, and position `0` is the one with only `false` bits. The
algorithm makes a single query:

1. Start at position `0` with control bit `true`, and apply a Hadamard gate to each qubit of the
   position. Now all positions have the same amplitude.
2. Make the query. This puts a minus sign on the positions where `x` is `true`.
3. Apply the Hadamard gates again, and measure the position.

After step 3, the amplitude of position `0` is the average of the signs from step 2. If `x` is
constant, all signs are equal, the average is `1` or `-1`, and the result is always `0`. If `x` is
balanced, the signs cancel, and the result is never `0`.

In Lean, `e` is the numbering of the positions, and `e.symm 0` is position `0`. The algorithm is
called {name}`bernsteinVazirani`, because it also solves another problem with that name. In the
theorems, {name}`Cslib.Quantum.run` gives the state after `1` query, and {name}`regProb` the
probability of measuring a given position:

```lean
example {N n : ℕ} (e : Fin N ≃ (Fin n → Bool)) (c : Bool) :
    regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e)
      (fun _ => c) 1) (e.symm 0) = 1 :=
  regProb_run_bernsteinVazirani_zero_of_const e c

example {N n : ℕ} (e : Fin N ≃ (Fin n → Bool))
    {x : Fin N → Bool} (hx : IsBalanced x) :
    regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e)
      x 1) (e.symm 0) = 0 :=
  regProb_run_bernsteinVazirani_zero_of_isBalanced e hx
```

For the deterministic side, {name}`SolvesDeutschJozsa` `F` says that the function `F` answers `true`
on constant inputs and `false` on balanced ones, and `DecisionTree.complexity F` is the number of
queries needed to compute `F` in the worst case:

```lean
example {N n : ℕ} (e : Fin N ≃ (Fin n → Bool)) (hn : 0 < n)
    {F : (Fin N → Bool) → Bool} (hF : SolvesDeutschJozsa F) :
    2 ^ (n - 1) + 1 ≤ DecisionTree.complexity F := by
  simpa using (deutschJozsa_separation e (by simpa)).2.2 F hF
```

So one quantum query does the work of `2 ^ (n - 1) + 1` ordinary ones. The comparison is only fair
if no mistakes are allowed. An algorithm that flips coins can look at a few random positions and be
right most of the time. The library also has problems where quantum algorithms beat those, such as
Simon's problem, in the module [`Simon`][simon].

# The Class BQP
%%%
tag := "quantum-bqp"
%%%

Which problems can a quantum computer solve in polynomial time? We need some more definitions, which
extend the ones above:

```lean
open Cslib.Complexity Turing.MultiTapeTM
```

One circuit only handles inputs of one length, so an algorithm is a family of circuits, one for each
length `n`. An ordinary computer has to be able to write down the circuit for length `n` in
polynomial time. Otherwise, the answers to hard problems could be hidden in the choice of the
circuits. This is a {name}`UniformCircuitFamily`, built from the Hadamard, NOT, CNOT and Toffoli
gates. The Toffoli gate flips its third bit if the first two are both `true`.

The register of a circuit can be longer than the input, and the remaining qubits start as `false`.
At the end we measure the register and look at qubit `0`. If it is `true`, the family _accepts_ the
input, and `F.acceptProb x` is the probability that this happens.

Here is a very small family. It has one qubit more than the input, so that qubit `0` always exists,
and no gates at all. So it accepts exactly the strings that begin with `true`:

```lean
def firstBit : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  -- An ordinary computer can write down the circuits.
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  -- The input fits, and there is at least one qubit.
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  -- Every gate is placed correctly, as there are none.
  wellFormed _ _ h := by simp at h

theorem acceptProb_firstBit (x : List Bool) :
    firstBit.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run
    (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil,
    measureProb_ket, mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl
```

A problem is in {name}`BQP` if some family gives the right answer with probability at least `2 / 3`
on every input. The name stands for _bounded-error quantum polynomial time_. As for the other
classes in the library, `enc` is the encoding of the inputs as bit strings:

```lean
example {α : Type} (enc : α ↪ List Bool) (A : Set α) :
    A ∈ BQP enc ↔ ∃ F : UniformCircuitFamily, ∀ a,
      (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3) :=
  mem_BQP
```

Our small family is always right, so it is good enough:

```lean
example : {x : List Bool | x.headD false = true} ∈
    BQP encBits := by
  refine mem_BQP.mpr ⟨firstBit, fun x => ?_⟩
  change (_ → _ ≤ firstBit.acceptProb x) ∧
    (_ → firstBit.acceptProb x ≤ _)
  rw [acceptProb_firstBit]
  by_cases hx : x.headD false = true
  · -- Probability `1` for the strings that begin with `true`.
    exact ⟨fun _ => by rw [ite_eq_left hx]; norm_num,
      fun h => absurd hx h⟩
  · -- Probability `0` for all others.
    exact ⟨fun h => absurd h hx,
      fun _ => by rw [ite_eq_right hx]; norm_num⟩
```

The number `2 / 3` is not special. By running a circuit many times and taking the majority, the
probability of a mistake can be made exponentially small
({name}`mem_BQP_iff_forall_errorExponent`).

How does {name}`BQP` compare to the classes in {ref "complexity-beyond-np"}[Complexity Beyond NP]?
A quantum computer can do everything that an ordinary computer can do in polynomial time, and it can
make coins with Hadamard gates. In the other direction, {name}`BQP` is contained in {name}`PP`. This
is a class for ordinary computers with coins, but without a safety margin: the members of a problem
have to be accepted with probability above `1 / 2`, however close to it, and all other inputs with
probability at most `1 / 2`. And {name}`PP` is contained in {name}`PSPACE`:

```lean
section
variable {α : Type} {enc : α ↪ List Bool}

example : P enc ⊆ BPP enc := P_subset_BPP
example : BPP enc ⊆ BQP enc := BPP_subset_BQP
example : BQP enc ⊆ PP enc := BQP_subset_PP
example : PP enc ⊆ PSPACE enc := PP_subset_PSPACE
end
```

Nobody has proved that {name}`BQP` is larger than {name}`P`. Such a proof would also show that
{name}`P` and {name}`PSPACE` are different, which is a famous open problem.

# Factoring with Shor's Algorithm
%%%
tag := "quantum-shor"
%%%

There is a good reason to believe that {name}`BQP` is larger than {name}`P`. In 1994, Peter Shor
found a quantum algorithm that factors integers in polynomial time. No ordinary algorithm is known
that does this, and the security of RSA encryption depends on factoring being hard.

A class contains yes-or-no problems, so the library asks a question about the factors. An instance
has a number `N` and a bound `k`, and it is in {name}`FACTORING` if `N` has a prime factor that is
at most `k`. The smallest prime factor of `15` is `3`:

```lean
example : (⟨15, 3⟩ : FactorBoundInstance) ∈ FACTORING :=
  ⟨3, Nat.prime_three, by norm_num, le_rfl⟩

example : (⟨15, 2⟩ : FactorBoundInstance) ∉ FACTORING := by
  rintro ⟨p, hp, hdvd, hle⟩
  have : p = 2 := le_antisymm hle hp.two_le
  subst this
  norm_num at hdvd
```

Shor's theorem says that this problem is in {name}`BQP`. The numbers are written in binary, so
polynomial time means polynomial in the number of digits:

```lean
example : FACTORING ∈ BQP encFactorBoundInstance :=
  FACTORING_mem_BQP
```

The proof has a quantum part and an ordinary part. The ordinary part turns factoring into another
problem. Pick a number `x` that has no common factor with `N`, and look at the remainders of `x`,
`x ^ 2`, `x ^ 3` and so on when divided by `N`. The first exponent `r` where the remainder is `1` is
called the _order_ of `x`. For `N = 15` and `x = 7`, the order is `4`:

```lean
example : [7 % 15, 7 ^ 2 % 15, 7 ^ 3 % 15, 7 ^ 4 % 15] =
    [7, 4, 13, 1] := by decide
```

If `r` is even, then `N` divides `x ^ r - 1`, which is the product of `x ^ (r / 2) - 1` and
`x ^ (r / 2) + 1`. If `N` does not divide the second of these either, then the first one has a
common factor with `N` that is neither `1` nor `N`. Here this gives the factor `3`:

```lean
example : Nat.gcd (7 ^ 2 - 1) 15 = 3 := by decide
```

This always works under the two conditions on `r`
({name}`Cslib.Quantum.one_lt_gcd_pow_half_sub_one`). If `N` is odd and not a power of a prime, at
least half of the possible `x` satisfy them
({name}`Cslib.Quantum.totient_le_two_mul_card_splitting`). So a few random choices are enough. The
other numbers are easy: an even number has the factor `2`, and a power of a prime can be factored by
taking roots.

What remains is to find the order `r`, and this is the quantum part. Multiplying by `x` only
rearranges the remainders that it acts on, so it can be done by a circuit. This operation has
special states that it only multiplies by a complex number of absolute value one. The angle of that
number is a fraction `s / r` of a full turn, for some `s`. Interference makes the angle visible: a
circuit with Hadamard gates turns it into measurement probabilities, and repeated measurements give
a good estimate of `s / r`. If `s` and `r` have no common factor, `r` can then be found as the
denominator of a simple fraction close to the estimate.

The library uses a version of this step due to Kitaev. For every number above `1` that is not prime,
the complete circuit finds a factor other than `1` and the number itself, with probability at least
`2 / 3` ({name}`Cslib.Quantum.exists_uniformCircuitFamily_factor`). Repeating it splits `N` into
primes, which answers the question in {name}`FACTORING`.

Shor's paper also solves the _discrete logarithm_ problem, on which other encryption methods depend.
An instance of {name}`DISCRETE_LOG` has a modulus `N`, a base `g` without a common factor with `N`,
a target `h` and a bound `k`, and asks if `g ^ ℓ` and `h` have the same remainder for some `ℓ ≤ k`:

```lean
example : DISCRETE_LOG ∈ BQP encDiscreteLogBoundInstance :=
  DISCRETE_LOG_mem_BQP
```

# How Far Can Grover's Speedup Go?
%%%
tag := "quantum-grover-limit"
%%%

Can a black-box quantum search keep improving from square-root queries to
constant queries?

*Answer.* Not in the black-box model used here. If exactly one of `N`
positions is marked and `N ≥ 2`, Grover's algorithm finds it with probability
at least `1 - 1/N` using `O(√N)` queries. The BBBV hybrid argument proves that
every algorithm which succeeds with probability at least `2/3` on all `N`
possible marked positions needs `Ω(√N)` queries. The two results therefore
match up to constants (for `N ≥ 3`, `1 - 1/N ≥ 2/3`). With just one position,
the marked position is known without querying.

## Grover search: the upper bound
%%%
tag := "quantum-grover-upper-bound"
%%%

The promise matters. The input to the upper bound is {name}`marked` `z`, the
Boolean function which is true only at `z`. The algorithm begins in the
uniform state, alternates a phase query with a reflection, and measures the
query register. For four positions, the theorem's lower bound is
`1 - 1/4 = 3/4`. The exact success formula ({name}`regProb_run_grover`) shows that one query
actually succeeds with certainty in this case.

The general theorem {name}`grover_success` chooses
`⌊π / (4 * arcsin (1 / √N))⌋` queries. It proves both that the marked
position is returned with probability at least `1 - 1/N` and that the number
of queries is at most `π√N/4`. Its source mapping follows
[Grover's algorithm][grover-paper] and the tighter analysis of
[Boyer, Brassard, Høyer and Tapp][bbht-paper].

## The hybrid argument: the lower bound
%%%
tag := "quantum-grover-lower-bound"
%%%

Could a different quantum algorithm do better? The lower bound allows arbitrary
input-independent isometries between queries and an arbitrary finite workspace `W`.
It assumes that one fixed algorithm and unit initial state return every possible
marked position with probability at least `2/3`. Then
{name}`card_sub_two_le` proves

> `N - 2 ≤ 144 T²`.

Why does limited querying force this bound? Compare the final state for each
marked input with the final state for the all-zero input. The latter is a
comparison input, not a member of the search promise. For all but at most two
indices, its probability of returning that index is at most `1/3`. Success with
probability at least `2/3` on the corresponding marked input then forces a
state-vector distance of at least `1/6` ({name}`regProb_sub_le`). But the sum of
these squared distances is at most `4 T²` ({name}`sum_sq_norm_run_sub_le`). Hence
`(N - 2)/36 ≤ 4 T²`, in real arithmetic, giving the displayed lower bound.

Even its coarse explicit constant makes the consequence visible. At
`N = 146` and `T = 0`, the checked inequality would read `144 ≤ 0`.
Therefore a zero-query algorithm cannot meet the uniform success hypothesis.

This comparison charges only calls to the oracle. The isometries between calls
are free, and {name}`grover` is a noncomputable mathematical construction.
So this is a tight theorem about *query complexity*, not by itself a
uniform-circuit or wall-clock implementation theorem. It also does not rule out
faster algorithms for inputs with additional structure or a different promise.

The upper-bound proof and its source comparison are in the
[Grover module][grover-source]. The lower-bound proof is the
[BBBV hybrid argument][search-source], with its model and constants stated in
the module docstring. The linked declarations are checked by Lean; the
proof explanation and numerical consequences above are derivations from them.
The historical explanation comes from the source mappings.

# Where to Go Next
%%%
tag := "quantum-next"
%%%

* *Searching.* Compare the exact upper and lower bounds for one marked item in
  {ref "quantum-grover-limit"}[How Far Can Grover's Speedup Go?].
* *Teleportation.* {name}`teleportation` moves the state of a qubit with an entangled pair and two
  ordinary bits.
* *Checking quantum proofs.* {name}`QMA` is the quantum version of {name}`NP`: the proof is a
  quantum state, and a quantum computer checks it. It contains {name}`BQP`
  ({name}`BQP_subset_QMA`).
* *Choosing the result.* If a quantum computer could pick the result of a measurement, even a very
  unlikely one, it could solve exactly the problems in {name}`PP` ({name}`PostBQP_eq_PP`).
* *Oracles.* If all algorithms may ask questions to the same black box, called an _oracle_, then for
  some oracle {name}`BQP` is strictly larger than {name}`BPP`
  ({name}`exists_BPPWithOracle_ssubset_BQPWithOracle`). For another oracle, {name}`BQP` does not
  contain {name}`NP` ({name}`exists_NPWithOracle_not_subset_BQPWithOracle`).

The [reference manual][quantum-manual] describes the circuit model and the classes in more detail.

[grover-paper]: https://arxiv.org/abs/quant-ph/9605043
[bbht-paper]: https://arxiv.org/abs/quant-ph/9605034
[grover-source]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/QueryComplexity/Quantum/Grover.lean
[search-source]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/QueryComplexity/Quantum/Search.lean
[teleportation]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/Circuit/Quantum/Teleportation.lean
[simon]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/QueryComplexity/Quantum/Simon.lean
[quantum-manual]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/circuits-logic-and-other-models/algebraic-and-quantum.md
