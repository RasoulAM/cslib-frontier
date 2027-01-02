/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Basic
public import CslibFrontier.Computability.Machines.Fractran.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Compiling counter machines to Fractran

Conway [Conway1987] simulates a counter machine by a Fractran program. We give an explicit
compilation `Fractran.ofCounterMachine M` of a counter machine `M`.

* Register `0` is the exponent of `2`; every other register `r` is the exponent of its own prime
  `regPrime r`.
* A control state is a pair of a program counter `s ≤ M.prog.length` and a parity bit; it is
  recorded by one prime `statePrime s b`. Every step flips the parity bit, so that a jump of an
  instruction to itself still changes the state prime. The program counter `M.prog.length` stands
  for every halted program counter.
* An instruction `inc r t` at `s` gives the fraction
  `statePrime t !b * regPrime r / statePrime s b`.
  An instruction `dec r t z` gives `statePrime t !b / (statePrime s b * regPrime r)` followed by
  `statePrime z !b / statePrime s b`.
* In the halted state the program empties the registers other than `0`, and then removes the
  state prime, which leaves `2 ^ (register 0)`.
* A last fraction `statePrime 0 false / 1` starts the run from a power of two.

No prime used is `3`. A configuration `c` with parity `b` is encoded as
`statePrime (min c.pc M.prog.length) b * ∏ r < M.maxRegister + 1, regPrime r ^ c.regs r`
(`Fractran.OfCounterMachine.encode`). One step of `M` is one step of the program on encodings
(`Fractran.OfCounterMachine.step_encode`), so the run from `2 ^ n` passes through the encodings of
the run of `M` on `n`, and none of these is a power of two.

## Main definitions

* `Cslib.Machines.Fractran.ofCounterMachine`: the Fractran program compiled from a counter
  machine.
* `Cslib.Machines.Fractran.OfCounterMachine.encode`: the encoding of configurations.

## Main results

* `Cslib.Machines.Fractran.OfCounterMachine.step_encode`: one step of the counter machine is one
  step of the compiled program on encodings.
* `Cslib.Machines.Fractran.ofCounterMachine_reaches₁_of_mem_eval`: when `M` halts on `n` with
  final configuration `c`, the run of the compiled program from `2 ^ n` reaches `2 ^ (c.regs 0)`.
* `Cslib.Machines.Fractran.halts_of_ofCounterMachine_reaches₁`: if the run from `2 ^ n` reaches a
  power of two after at least one step, then `M` halts on `n`.
* `Cslib.Machines.Fractran.mem_firstReturnSet_ofCounterMachine`: the first-return set of the
  compiled program is the halting set of `M`.
* `Cslib.Machines.Fractran.exists_of_counterMachine`: some Fractran program in which `3` divides
  no numerator and no denominator has the halting set of `M` as its first-return set.

## References

* [J. H. Conway, *FRACTRAN: a simple universal programming language for arithmetic*][Conway1987]
* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines

namespace Fractran

namespace OfCounterMachine

open CounterMachine

/-! ### Primes -/

/-- The primes from `5` on: `bigPrime k` is the `(k + 2)`-th prime, counting from `0`. -/
private noncomputable def bigPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 2)

/-- The prime of register `r`: `2` for register `0`, and an odd-indexed `bigPrime` otherwise. -/
private noncomputable def regPrime : ℕ → ℕ
  | 0 => 2
  | r + 1 => bigPrime (2 * r + 1)

/-- The prime of the control state with program counter `s` and parity `b`: an even-indexed
`bigPrime`. -/
private noncomputable def statePrime (s : ℕ) (b : Bool) : ℕ :=
  bigPrime (2 * (2 * s + b.toNat))

private theorem bigPrime_prime (k : ℕ) : (bigPrime k).Prime := Nat.prime_nth_prime _

private theorem bigPrime_injective : Function.Injective bigPrime := fun _ _ h =>
  Nat.add_right_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h)

private theorem three_lt_bigPrime (k : ℕ) : 3 < bigPrime k := by
  rw [← Nat.nth_prime_one_eq_three]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem regPrime_prime (r : ℕ) : (regPrime r).Prime := by
  cases r
  · exact Nat.prime_two
  · exact bigPrime_prime _

private theorem regPrime_ne_three (r : ℕ) : regPrime r ≠ 3 := by
  cases r
  · decide
  · exact (three_lt_bigPrime _).ne'

private theorem regPrime_injective : Function.Injective regPrime := by
  intro r r' h
  cases r <;> cases r'
  · rfl
  · exact absurd h (by have := three_lt_bigPrime (2 * ‹ℕ› + 1); simp only [regPrime]; omega)
  · exact absurd h (by have := three_lt_bigPrime (2 * ‹ℕ› + 1); simp only [regPrime]; omega)
  · have := bigPrime_injective h
    omega

private theorem statePrime_prime (s : ℕ) (b : Bool) : (statePrime s b).Prime := bigPrime_prime _

private theorem statePrime_ne_three (s : ℕ) (b : Bool) : statePrime s b ≠ 3 :=
  (three_lt_bigPrime _).ne'

private theorem statePrime_inj {s s' : ℕ} {b b' : Bool} :
    statePrime s b = statePrime s' b' ↔ s = s' ∧ b = b' := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ rfl⟩
  have := bigPrime_injective h
  cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at this <;>
    first | exact ⟨by omega, rfl⟩ | omega

private theorem statePrime_ne_regPrime (s : ℕ) (b : Bool) (r : ℕ) :
    statePrime s b ≠ regPrime r := by
  cases r
  · have := three_lt_bigPrime (2 * (2 * s + b.toNat))
    simp only [statePrime, regPrime]
    omega
  · intro h
    have := bigPrime_injective h
    omega

/-! ### Encoding of configurations -/

variable (M : CounterMachine)

/-- The registers that the encoding records: `0, …, M.maxRegister`. -/
private def numRegs : ℕ := M.maxRegister + 1

private theorem numRegs_pos : 0 < numRegs M := Nat.succ_pos _

/-- The register contents as a number: `∏ r < N, regPrime r ^ regs r`. -/
private noncomputable def regVal (N : ℕ) (regs : ℕ → ℕ) : ℕ :=
  ∏ r ∈ Finset.range N, regPrime r ^ regs r

/-- The encoding of the configuration `c` with parity `b`. Halted program counters are all
recorded as `M.prog.length`. -/
noncomputable def encode (c : Cfg) (b : Bool) : ℕ :=
  statePrime (min c.pc M.prog.length) b * regVal (numRegs M) c.regs

/-- The state prime of a jump target `t`, with parity `b`. -/
private noncomputable def target (t : ℕ) (b : Bool) : ℕ := statePrime (min t M.prog.length) b

/-! ### The fractions, as pairs (numerator, denominator) -/

/-- The fractions of the instruction `i` at program counter `s` with parity `b`. -/
private noncomputable def instrBlock (s : ℕ) (b : Bool) : Instr → List (ℕ × ℕ)
  | .inc r t => [(target M t (!b) * regPrime r, statePrime s b)]
  | .dec r t z => [(target M t (!b), statePrime s b * regPrime r),
      (target M z (!b), statePrime s b)]

/-- The fractions of the halted state with parity `b` that empty one register other than `0`. -/
private noncomputable def cleanBlock (b : Bool) : List (ℕ × ℕ) :=
  (List.range' 1 M.maxRegister).map fun r =>
    (statePrime M.prog.length (!b), statePrime M.prog.length b * regPrime r)

/-- The fractions of the halted state with parity `b`: empty the registers, then drop the state
prime. -/
private noncomputable def haltBlock (b : Bool) : List (ℕ × ℕ) :=
  cleanBlock M b ++ [(1, statePrime M.prog.length b)]

/-- The fractions of the control state `x`. -/
private noncomputable def block (x : ℕ × Bool) : List (ℕ × ℕ) :=
  match M.prog[x.1]? with
  | some i => instrBlock M x.1 x.2 i
  | none => haltBlock M x.2

/-- The control states: program counters up to `M.prog.length`, with both parities. -/
private def states : List (ℕ × Bool) :=
  (List.range (M.prog.length + 1)).flatMap fun s => [(s, false), (s, true)]

/-- The fraction that starts a run from a power of two. -/
private noncomputable def startPair : ℕ × ℕ := (statePrime 0 false, 1)

/-- All fractions, in order, as pairs (numerator, denominator). -/
private noncomputable def pairs : List (ℕ × ℕ) := (states M).flatMap (block M) ++ [startPair]

/-- A pair (numerator, denominator) as a rational number. -/
private def toRat (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) : ℚ) / ((p.2 : ℤ) : ℚ)

/-- A pair is *valid* when both entries are positive, coprime, and not divisible by `3`. -/
private def Valid (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧ ¬3 ∣ p.1 ∧ ¬3 ∣ p.2

private theorem not_three_dvd_prime {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : ¬3 ∣ p := fun h =>
  h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm

private theorem valid_prime_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) : Valid (p, q) :=
  ⟨hp.pos, hq.pos, (Nat.coprime_primes hp hq).mpr hpq, not_three_dvd_prime hp hp3,
    not_three_dvd_prime hq hq3⟩

private theorem valid_mul_left {p q r : ℕ} (h : Valid (p, q)) (hr : Valid (r, q)) :
    Valid (p * r, q) :=
  ⟨Nat.mul_pos h.1 hr.1, h.2.1, Nat.Coprime.mul_left h.2.2.1 hr.2.2.1,
    Nat.prime_three.not_dvd_mul h.2.2.2.1 hr.2.2.2.1, h.2.2.2.2⟩

private theorem valid_mul_right {p q r : ℕ} (h : Valid (p, q)) (hr : Valid (p, r)) :
    Valid (p, q * r) :=
  ⟨h.1, Nat.mul_pos h.2.1 hr.2.1, Nat.Coprime.mul_right h.2.2.1 hr.2.2.1, h.2.2.2.1,
    Nat.prime_three.not_dvd_mul h.2.2.2.2 hr.2.2.2.2⟩

private theorem valid_state_state {s s' : ℕ} {b : Bool} :
    Valid (statePrime s' (!b), statePrime s b) :=
  valid_prime_prime (statePrime_prime _ _) (statePrime_prime _ _)
    (fun h => by cases b <;> simp [statePrime_inj] at h) (statePrime_ne_three _ _)
    (statePrime_ne_three _ _)

private theorem valid_state_reg {s r : ℕ} {b : Bool} : Valid (statePrime s b, regPrime r) :=
  valid_prime_prime (statePrime_prime _ _) (regPrime_prime _) (statePrime_ne_regPrime _ _ _)
    (statePrime_ne_three _ _) (regPrime_ne_three _)

private theorem valid_reg_state {s r : ℕ} {b : Bool} : Valid (regPrime r, statePrime s b) :=
  valid_prime_prime (regPrime_prime _) (statePrime_prime _ _)
    (statePrime_ne_regPrime _ _ _).symm (regPrime_ne_three _) (statePrime_ne_three _ _)

private theorem valid_of_mem_pairs {p : ℕ × ℕ} (hp : p ∈ pairs M) : Valid p := by
  simp only [pairs, List.mem_append, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with ⟨x, -, hx⟩ | rfl
  · simp only [block] at hx
    split at hx
    · rename_i i _
      cases i with
      | inc r t =>
        simp only [instrBlock, List.mem_singleton] at hx
        subst hx
        exact valid_mul_left valid_state_state valid_reg_state
      | dec r t z =>
        simp only [instrBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact valid_mul_right valid_state_state valid_state_reg
        · exact valid_state_state
    · simp only [haltBlock, cleanBlock, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨r, -, rfl⟩ | rfl
      · exact valid_mul_right valid_state_state valid_state_reg
      · exact ⟨Nat.one_pos, (statePrime_prime _ _).pos, Nat.coprime_one_left _, by omega,
          not_three_dvd_prime (statePrime_prime _ _) (statePrime_ne_three _ _)⟩
  · change Valid (statePrime 0 false, 1)
    exact ⟨(statePrime_prime _ _).pos, Nat.one_pos, Nat.coprime_one_right _,
      not_three_dvd_prime (statePrime_prime _ _) (statePrime_ne_three _ _), by omega⟩

private theorem toRat_den {p : ℕ × ℕ} (hp : Valid p) : (toRat p).den = p.2 := by
  rw [toRat]
  have := Rat.den_div_eq_of_coprime (a := (p.1 : ℤ)) (b := (p.2 : ℤ)) (by exact_mod_cast hp.2.1)
    (by simpa using hp.2.2.1)
  exact_mod_cast this

private theorem toRat_num {p : ℕ × ℕ} (hp : Valid p) : (toRat p).num.natAbs = p.1 := by
  rw [toRat, Rat.num_div_eq_of_coprime (by exact_mod_cast hp.2.1) (by simpa using hp.2.2.1)]
  rfl

end OfCounterMachine

open OfCounterMachine

/-- Conway's compilation of the counter machine `M` to a Fractran program. -/
noncomputable def ofCounterMachine (M : CounterMachine) : Fractran where
  fractions := (pairs M).map toRat
  pos q hq := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have h := valid_of_mem_pairs M hp
    exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)

namespace OfCounterMachine

open CounterMachine

variable (M : CounterMachine)

private theorem find?_map_toRat (n : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, Valid p) :
    ((l.map toRat).find? fun q => decide (q.den ∣ n)).map (fun q => n / q.den * q.num.natAbs) =
      (l.find? fun p => decide (p.2 ∣ n)).map fun p => n / p.2 * p.1 := by
  rw [List.find?_map, Option.map_map,
    List.find?_congr (p₂ := fun p => decide (p.2 ∣ n)) rfl fun p hp => by
      simp [toRat_den (h p hp)]]
  refine Option.map_congr fun p hp => ?_
  have hp := h p (List.mem_of_find?_eq_some hp)
  simp [toRat_den hp, toRat_num hp]

/-- The step of the compiled program, in terms of the pairs. -/
private theorem step_ofCounterMachine (n : ℕ) :
    (ofCounterMachine M).step n =
      ((pairs M).find? fun p => decide (p.2 ∣ n)).map fun p => n / p.2 * p.1 :=
  find?_map_toRat n (pairs M) fun _ => valid_of_mem_pairs M

private theorem find?_flatMap_eq_of_forall_ne {α β : Type*} [DecidableEq α] (p : β → Bool)
    (g : α → List β) (k : α) :
    ∀ l : List α, (∀ x ∈ l, x ≠ k → ∀ y ∈ g x, p y = false) →
      (l.flatMap g).find? p = if k ∈ l then (g k).find? p else none
  | [], _ => rfl
  | x :: l, h => by
    have ih := find?_flatMap_eq_of_forall_ne p g k l fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, List.find?_append, ih]
    by_cases hx : x = k
    · subst hx
      by_cases hl : x ∈ l <;> simp [hl]
    · have : (g x).find? p = none := List.find?_eq_none.mpr fun y hy => by
        simp [h x List.mem_cons_self hx y hy]
      simp [this, Ne.symm hx]

private theorem mem_states_iff {x : ℕ × Bool} : x ∈ states M ↔ x.1 ≤ M.prog.length := by
  obtain ⟨s, b⟩ := x
  cases b <;> simp [states]

private theorem statePrime_dvd_of_mem_block {x : ℕ × Bool} (hx : x.1 ≤ M.prog.length)
    {y : ℕ × ℕ} (hy : y ∈ block M x) : statePrime x.1 x.2 ∣ y.2 := by
  simp only [block] at hy
  split at hy
  · rename_i i _
    cases i <;> simp only [instrBlock, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy
      exact dvd_rfl
    · rcases hy with rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_rfl
  · rename_i h
    have : x.1 = M.prog.length :=
      le_antisymm hx (List.getElem?_eq_none_iff.mp h)
    simp only [haltBlock, cleanBlock, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨r, -, rfl⟩ | rfl
    · exact this ▸ dvd_mul_right _ _
    · exact this ▸ dvd_rfl

/-! ### Divisibility of encodings -/

private theorem coprime_regVal {p N : ℕ} (regs : ℕ → ℕ)
    (h : ∀ r ∈ Finset.range N, regs r ≠ 0 → p.Coprime (regPrime r)) :
    p.Coprime (regVal N regs) := by
  refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
  by_cases h0 : regs r = 0
  · simp [h0]
  · exact (h r hr h0).pow_right _

private theorem statePrime_dvd_mul_regVal_iff {s s' N : ℕ} {b b' : Bool} (regs : ℕ → ℕ) :
    statePrime s' b' ∣ statePrime s b * regVal N regs ↔ s' = s ∧ b' = b := by
  constructor
  · intro h
    by_contra hne
    have hp := statePrime_prime s' b'
    have hc : (statePrime s' b').Coprime (statePrime s b * regVal N regs) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes hp (statePrime_prime _ _)).mpr
        (fun h' => hne (statePrime_inj.mp h')))
        (coprime_regVal regs fun r _ _ => (Nat.coprime_primes hp (regPrime_prime r)).mpr
          (statePrime_ne_regPrime _ _ _))
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
  · rintro ⟨rfl, rfl⟩
    exact dvd_mul_right _ _

private theorem regVal_update {N r : ℕ} (hr : r < N) (regs : ℕ → ℕ) (v : ℕ) :
    regVal N (Function.update regs r v) =
      regPrime r ^ v * ∏ x ∈ Finset.range N \ {r}, regPrime x ^ regs x := by
  have : (fun x => regPrime x ^ Function.update regs r v x) =
      Function.update (fun x => regPrime x ^ regs x) r (regPrime r ^ v) := by
    funext x
    by_cases hx : x = r
    · subst hx
      simp
    · simp [hx]
  rw [regVal, this, Finset.prod_update_of_mem (Finset.mem_range.mpr hr)]

private theorem regVal_eq {N r : ℕ} (hr : r < N) (regs : ℕ → ℕ) :
    regVal N regs = regPrime r ^ regs r * ∏ x ∈ Finset.range N \ {r}, regPrime x ^ regs x := by
  rw [← regVal_update hr, Function.update_eq_self]

private theorem regVal_update_succ {N r : ℕ} (hr : r < N) (regs : ℕ → ℕ) :
    regVal N (Function.update regs r (regs r + 1)) = regVal N regs * regPrime r := by
  rw [regVal_update hr, regVal_eq hr, pow_succ]
  ring

private theorem regVal_update_pred {N r : ℕ} (hr : r < N) {regs : ℕ → ℕ}
    (h : regs r ≠ 0) :
    regVal N regs = regVal N (Function.update regs r (regs r - 1)) * regPrime r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [regVal_update hr, regVal_eq hr, hk, Nat.succ_sub_one, pow_succ]
  ring

private theorem regPrime_dvd_regVal_iff {N r : ℕ} (hr : r < N) (regs : ℕ → ℕ) :
    regPrime r ∣ regVal N regs ↔ regs r ≠ 0 := by
  constructor
  · intro h h0
    have hc : (regPrime r).Coprime (regVal N regs) := coprime_regVal regs fun r' _ h' =>
      (Nat.coprime_primes (regPrime_prime r) (regPrime_prime r')).mpr fun he => by
        rw [regPrime_injective he] at h0
        exact h' h0
    exact (regPrime_prime r).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
  · intro h
    rw [regVal_update_pred hr h]
    exact dvd_mul_left _ _

private theorem regVal_eq_two_pow {N : ℕ} (hN : 0 < N) {regs : ℕ → ℕ}
    (h : ∀ r, 1 ≤ r → r < N → regs r = 0) : regVal N regs = 2 ^ regs 0 := by
  rw [regVal, Finset.prod_eq_single 0]
  · rfl
  · intro r hr hr0
    rw [h r (Nat.pos_of_ne_zero hr0) (Finset.mem_range.mp hr), pow_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr hN) h0

/-! ### Simulation -/

/-- The fractions applicable to an encoding are those of its control state. -/
private theorem find?_pairs_encode (c : Cfg) (b : Bool) :
    (pairs M).find? (fun p => decide (p.2 ∣ encode M c b)) =
      ((block M (min c.pc M.prog.length, b)).find? fun p => decide (p.2 ∣ encode M c b)).or
        ([startPair].find? fun p => decide (p.2 ∣ encode M c b)) := by
  rw [pairs, List.find?_append, find?_flatMap_eq_of_forall_ne _ _ (min c.pc M.prog.length, b),
    ite_eq_left_of_eq_true _ _ (eq_true ((mem_states_iff M).mpr (min_le_right _ _)))]
  intro x hx hne y hy
  have h1 := statePrime_dvd_of_mem_block M ((mem_states_iff M).mp hx) hy
  simp only [decide_eq_false_iff_not]
  intro h2
  rw [encode] at h2
  have := (statePrime_dvd_mul_regVal_iff (N := (numRegs M)) c.regs).mp (h1.trans h2)
  exact hne (Prod.ext this.1 this.2)

/-- One step of the counter machine is one step of the compiled program on encodings, and flips
the parity bit. -/
theorem step_encode {c c' : Cfg} (h : M.step c = some c') (b : Bool) :
    (ofCounterMachine M).step (encode M c b) = some (encode M c' (!b)) := by
  have hlt : c.pc < M.prog.length := by
    by_contra hge
    rw [(M.step_eq_none_iff c).mpr (Nat.le_of_not_lt hge)] at h
    cases h
  obtain ⟨i, hi⟩ : ∃ i, M.prog[c.pc]? = some i :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hr := reg_lt_maxRegister (List.mem_of_getElem? hi)
  have hmin : min c.pc M.prog.length = c.pc := min_eq_left hlt.le
  have hN : i.reg < (numRegs M) := by unfold numRegs; omega
  rw [step_ofCounterMachine, find?_pairs_encode]
  simp only [block, hmin, hi]
  have henc : encode M c b = statePrime c.pc b * regVal (numRegs M) c.regs := by
    rw [encode, hmin]
  have hsp := (statePrime_prime c.pc b).pos
  cases i with
  | inc r t =>
    simp only [Instr.reg] at hN
    simp only [CounterMachine.step, hi, Option.some.injEq] at h
    subst h
    simp only [instrBlock, List.find?_cons, henc, dvd_mul_right, decide_true,
      Option.some_or, Option.map_some]
    rw [encode, regVal_update_succ hN, Nat.mul_div_cancel_left _ hsp, target]
    ring_nf
  | dec r t z =>
    simp only [Instr.reg] at hN
    by_cases h0 : c.regs r = 0
    · simp only [CounterMachine.step, hi, h0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hnd : ¬statePrime c.pc b * regPrime r ∣
          statePrime c.pc b * regVal (numRegs M) c.regs :=
        fun hd => (regPrime_dvd_regVal_iff hN c.regs).mp (Nat.dvd_of_mul_dvd_mul_left hsp hd) h0
      simp only [instrBlock, List.find?_cons, henc, hnd, decide_false, dvd_mul_right,
        decide_true, Option.some_or, Option.map_some]
      rw [encode, Nat.mul_div_cancel_left _ hsp, target]
      ring_nf
    · simp only [CounterMachine.step, hi, h0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hd : statePrime c.pc b * regPrime r ∣ statePrime c.pc b * regVal (numRegs M) c.regs :=
        Nat.mul_dvd_mul_left _ ((regPrime_dvd_regVal_iff hN c.regs).mpr h0)
      simp only [instrBlock, List.find?_cons, henc, hd, decide_true, Option.some_or,
        Option.map_some]
      rw [encode, regVal_update_pred hN h0, Nat.mul_left_comm (statePrime c.pc b),
        Nat.mul_div_cancel _ (Nat.mul_pos hsp (regPrime_prime r).pos), target]
      ring_nf

/-- A run of the counter machine is followed by the compiled program on encodings. -/
private theorem reaches_encode {c c' : Cfg} (h : StateTransition.Reaches M.step c c') (b : Bool) :
    ∃ b', StateTransition.Reaches (ofCounterMachine M).step (encode M c b) (encode M c' b') := by
  induction h with
  | refl => exact ⟨b, Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨b', h'⟩ := ih
    exact ⟨!b', h'.tail (step_encode M hst b')⟩

/-- In the halted state the compiled program empties the registers other than `0` and then drops
the state prime. -/
private theorem reaches₁_halted (b : Bool) (regs : ℕ → ℕ) :
    StateTransition.Reaches₁ (ofCounterMachine M).step
      (statePrime M.prog.length b * regVal (numRegs M) regs) (2 ^ regs 0) := by
  induction hm : ∑ r ∈ Finset.range (numRegs M), regs r using Nat.strong_induction_on
    generalizing b regs with
  | _ m ih =>
  have hsp := (statePrime_prime M.prog.length b).pos
  have hblock : block M (M.prog.length, b) = haltBlock M b := by
    simp only [block]
    rw [List.getElem?_eq_none_iff.mpr le_rfl]
  generalize hv : statePrime M.prog.length b * regVal (numRegs M) regs = v
  have hstep : (ofCounterMachine M).step v =
      (((cleanBlock M b).find? fun p => decide (p.2 ∣ v)).or
        (some (1, statePrime M.prog.length b))).map fun p => v / p.2 * p.1 := by
    have := find?_pairs_encode M ⟨M.prog.length, regs⟩ b
    simp only [encode, min_self, hv] at this
    rw [step_ofCounterMachine, this, hblock, haltBlock, List.find?_append, ← hv]
    simp
  rcases hc : (cleanBlock M b).find? (fun p => decide (p.2 ∣ v)) with _ | ⟨y⟩
  · -- every register other than `0` is empty: drop the state prime
    have hz : ∀ r, 1 ≤ r → r < (numRegs M) → regs r = 0 := by
      intro r hr1 hrN
      by_contra h0
      have := List.find?_eq_none.mp hc
        (statePrime M.prog.length (!b), statePrime M.prog.length b * regPrime r)
        (List.mem_map.mpr ⟨r, List.mem_range'_1.mpr
          ⟨hr1, by unfold numRegs at hrN; omega⟩, rfl⟩)
      exact this (decide_eq_true (hv ▸ Nat.mul_dvd_mul_left _
        ((regPrime_dvd_regVal_iff hrN regs).mpr h0)))
    rw [hc] at hstep
    refine Relation.TransGen.single ?_
    simp only [Option.none_or, Option.map_some] at hstep
    rw [Option.mem_def, hstep, ← hv, Nat.mul_div_cancel_left _ hsp, mul_one,
      regVal_eq_two_pow (numRegs_pos M) hz]
  · -- empty one register `r ≠ 0` by one
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hc)
    have hdvd := List.find?_some hc
    simp only [decide_eq_true_eq, ← hv] at hdvd
    obtain ⟨hr1, hrN⟩ := List.mem_range'_1.mp hr
    have hrN' : r < (numRegs M) := by unfold numRegs; omega
    have h0 : regs r ≠ 0 := (regPrime_dvd_regVal_iff hrN' regs).mp
      (Nat.dvd_of_mul_dvd_mul_left hsp hdvd)
    rw [hc] at hstep
    simp only [Option.some_or, Option.map_some] at hstep
    set regs' := Function.update regs r (regs r - 1)
    have hnext : v / (statePrime M.prog.length b * regPrime r) * statePrime M.prog.length (!b) =
        statePrime M.prog.length (!b) * regVal (numRegs M) regs' := by
      rw [← hv, regVal_update_pred hrN' h0, Nat.mul_left_comm (statePrime M.prog.length b),
        Nat.mul_div_cancel _ (Nat.mul_pos hsp (regPrime_prime r).pos), mul_comm]
    have hlt : ∑ x ∈ Finset.range (numRegs M), regs' x < m := by
      rw [← hm, Finset.sum_update_of_mem (Finset.mem_range.mpr hrN'),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_range.mpr hrN') regs]
      omega
    have h0' : regs' 0 = regs 0 := Function.update_of_ne (by omega) _ _
    rw [← h0']
    exact Relation.TransGen.head (by rw [Option.mem_def, hstep, hnext])
      (ih _ hlt (!b) regs' rfl)

/-- From a power of two, the compiled program enters the encoding of the initial configuration. -/
private theorem step_two_pow (n : ℕ) :
    (ofCounterMachine M).step (2 ^ n) = some (encode M (init n) false) := by
  have hnone : ((states M).flatMap (block M)).find? (fun p => decide (p.2 ∣ 2 ^ n)) = none := by
    refine List.find?_eq_none.mpr fun y hy => ?_
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    have h1 := statePrime_dvd_of_mem_block M ((mem_states_iff M).mp hx) hy
    simp only [decide_eq_true_eq]
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq (statePrime_prime _ _) Nat.prime_two).mp
      ((statePrime_prime _ _).dvd_of_dvd_pow (h1.trans h2))
    exact statePrime_ne_regPrime x.1 x.2 0 this
  rw [step_ofCounterMachine, pairs, List.find?_append, hnone]
  simp only [startPair, List.find?_cons, isUnit_one, IsUnit.dvd, decide_true, Option.none_or,
    Option.map_some, Nat.div_one, encode, init, Nat.zero_min]
  rw [regVal_eq_two_pow (numRegs_pos M) fun r hr _ => by
    rw [Function.update_of_ne (by omega)]]
  simp [mul_comm]

/-- An encoding is never a power of two. -/
private theorem encode_ne_two_pow (c : Cfg) (b : Bool) (m : ℕ) : encode M c b ≠ 2 ^ m := by
  intro h
  have h1 : statePrime (min c.pc M.prog.length) b ∣ 2 ^ m := h ▸ dvd_mul_right _ _
  have := (Nat.prime_dvd_prime_iff_eq (statePrime_prime _ _) Nat.prime_two).mp
    ((statePrime_prime _ _).dvd_of_dvd_pow h1)
  exact statePrime_ne_regPrime _ _ 0 this

end OfCounterMachine

open OfCounterMachine CounterMachine

/-- When the counter machine `M` halts on `n` with final configuration `c`, the run of the
compiled program from `2 ^ n` reaches `2 ^ (c.regs 0)`. -/
theorem ofCounterMachine_reaches₁_of_mem_eval (M : CounterMachine) {n : ℕ} {c : Cfg}
    (h : c ∈ StateTransition.eval M.step (init n)) :
    StateTransition.Reaches₁ (ofCounterMachine M).step (2 ^ n) (2 ^ c.regs 0) := by
  obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp h
  have hge := (M.step_eq_none_iff c).mp hnone
  obtain ⟨b, hb⟩ := reaches_encode M hreach false
  have h1 : StateTransition.Reaches₁ (ofCounterMachine M).step (2 ^ n) (encode M c b) :=
    Relation.TransGen.head' (step_two_pow M n) hb
  have h2 := reaches₁_halted M b c.regs
  rw [encode, min_eq_right hge] at h1
  exact h1.trans h2

/-- If the run of the compiled program from `2 ^ n` reaches a power of two after at least one
step, then the counter machine `M` halts on `n`. -/
theorem halts_of_ofCounterMachine_reaches₁ (M : CounterMachine) {n m : ℕ}
    (h : StateTransition.Reaches₁ (ofCounterMachine M).step (2 ^ n) (2 ^ m)) : M.Halts n := by
  by_contra hn
  have key : ∀ v, StateTransition.Reaches₁ (ofCounterMachine M).step (2 ^ n) v →
      ∃ c b, StateTransition.Reaches M.step (init n) c ∧ v = encode M c b := by
    intro v hv
    induction hv with
    | single hs =>
      rw [Option.mem_def, step_two_pow] at hs
      exact ⟨_, false, Relation.ReflTransGen.refl, (Option.some_inj.mp hs).symm⟩
    | tail _ hs ih =>
      obtain ⟨c, b, hc, rfl⟩ := ih
      rcases hst : M.step c with _ | c'
      · exact absurd (M.halts_iff.mpr ⟨c, StateTransition.mem_eval.mpr ⟨hc, hst⟩⟩) hn
      · rw [Option.mem_def, step_encode M hst] at hs
        exact ⟨c', !b, hc.tail hst, (Option.some_inj.mp hs).symm⟩
  obtain ⟨c, b, -, hcb⟩ := key _ h
  exact encode_ne_two_pow M c b m hcb.symm

/-- The first-return set of the compiled program is the halting set of `M`. -/
theorem mem_firstReturnSet_ofCounterMachine (M : CounterMachine) (n : ℕ) :
    n ∈ (ofCounterMachine M).firstReturnSet ↔ M.Halts n := by
  rw [mem_firstReturnSet]
  constructor
  · rintro ⟨m, hm⟩
    exact halts_of_ofCounterMachine_reaches₁ M hm
  · intro h
    obtain ⟨c, hc⟩ := M.halts_iff.mp h
    exact ⟨_, ofCounterMachine_reaches₁_of_mem_eval M hc⟩

/-- No numerator and no denominator of the compiled program is divisible by `3`. -/
theorem not_three_dvd_of_mem_ofCounterMachine (M : CounterMachine) {q : ℚ}
    (hq : q ∈ (ofCounterMachine M).fractions) : ¬3 ∣ q.num.natAbs ∧ ¬3 ∣ q.den := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have h := valid_of_mem_pairs M hp
  rw [toRat_num h, toRat_den h]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Conway: for every counter machine `M` some Fractran program, in which `3` divides no
numerator and no denominator, has the halting set of `M` as its first-return set. -/
theorem exists_of_counterMachine (M : CounterMachine) :
    ∃ F : Fractran, (∀ q ∈ F.fractions, ¬3 ∣ q.num.natAbs ∧ ¬3 ∣ q.den) ∧
      ∀ n, n ∈ F.firstReturnSet ↔ M.Halts n :=
  ⟨ofCounterMachine M, fun _ => not_three_dvd_of_mem_ofCounterMachine M,
    mem_firstReturnSet_ofCounterMachine M⟩

end Fractran

end Cslib.Machines
