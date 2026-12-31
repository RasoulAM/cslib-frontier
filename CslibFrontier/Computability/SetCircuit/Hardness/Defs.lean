/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import CslibFrontier.Computability.Machines.Fractran.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Defs

/-!
# Definitions for the hardness of membership with few complex gates

This file fixes the vocabulary of the proof, after [Anonymous][Anonymous2026SetCircuits], that
circuits with two complex multiplications and one complex addition are hard for the sets
truth-table reducible to the halting problem.

* Sets of numbers: double powers `dpow j = 2 ^ 2 ^ j`, the numbers `V` not divisible by `7`,
  powers of two `Pow`, double powers from index `4` on `PP`, the set `Q3`, and the sets
  `dplus R = {dpow r + 2 | r ∈ R}`. A *divisor set* `X * V` (pointwise product) collects the
  elements of `V` with a divisor in `X ⊆ V`.
* Constructibility: a family of sets is `(k, ℓ)`-constructible (`Constructible`) when one circuit
  with at most `k` complex multiplications and `ℓ` complex additions computes, for each member
  `X`, some affine image `D X + θ` with an *admissible scale* `D = 2 ^ a * 7 ^ b`.
* Shaped numbers `2 ^ z + 2 * dpow u` and their splits `dpow t + y` (`IsShaped`, `IsSplit`).
* For a Fractran program: addresses, their configurations and successors, marks, and accepting
  witnesses (`Addr`).

## Main definitions

* `Cslib.SetCircuit.Hardness.Constructible`, `Cslib.SetCircuit.Hardness.PurelyConstructible`.
* `Cslib.SetCircuit.Hardness.IsShaped`, `Cslib.SetCircuit.Hardness.IsSplit`.
* `Cslib.SetCircuit.Hardness.Addr.succ`, `Cslib.SetCircuit.Hardness.Addr.Marked`,
  `Cslib.SetCircuit.Hardness.Addr.IsAcceptingWitness`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

@[expose] public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise

/-! ### Sets of numbers -/

/-- The double power `2 ^ 2 ^ j`, written `P_j` in the source. -/
def dpow (j : ℕ) : ℕ := 2 ^ 2 ^ j

/-- Double powers are strictly increasing in the index. -/
theorem dpow_lt_dpow {a b : ℕ} : dpow a < dpow b ↔ a < b := by
  rw [dpow, dpow, Nat.pow_lt_pow_iff_right Nat.one_lt_two,
    Nat.pow_lt_pow_iff_right Nat.one_lt_two]

/-- The positive numbers not divisible by `7`. -/
def V : Set ℕ := {w | 0 < w ∧ ¬7 ∣ w}

/-- The powers of two. -/
def Pow : Set ℕ := Set.range (2 ^ ·)

/-- The double powers `dpow j` with `j ≥ 4`. -/
def PP : Set ℕ := dpow '' {j | 4 ≤ j}

/-- The elements of `V` that are `3` modulo `4`. -/
def Q3 : Set ℕ := {w | w ∈ V ∧ w % 4 = 3}

/-- The numbers `dpow r + 2` for `r ∈ R`, written `𝒟_R` in the source. -/
def dplus (R : Set ℕ) : Set ℕ := (dpow · + 2) '' R

/-! ### Constructible families -/

/-- An admissible scale: a product of powers of `2` and `7`. -/
def Admissible (D : ℕ) : Prop := ∃ a b, D = 2 ^ a * 7 ^ b

/-- A set is ultimately periodic with some threshold and positive period. -/
def UltimatelyPeriodic (X : Set ℕ) : Prop := ∃ t p, 0 < p ∧ ∀ n ≥ t, n ∈ X ↔ n + p ∈ X

/-- The affine image `D X + θ`. -/
def affine (D θ : ℕ) (X : Set ℕ) : Set ℕ := (fun x => D * x + θ) '' X

/-- Gate `g` of `C` computes `D X + θ` for an admissible `D`. -/
def Computes (C : Circuit) (X : Set ℕ) (θ : ℕ) : Prop :=
  ∃ D, Admissible D ∧ ∃ g < C.gates.length, C.values.getD g ∅ = affine D θ X

/-- A family `F` is `(k, ℓ)`-constructible: a single well-formed circuit with at most `k` complex
multiplications and at most `ℓ` complex additions computes an admissible affine image of every
member of `F`. -/
def Constructible (k ℓ : ℕ) (F : Set (Set ℕ)) : Prop :=
  ∃ C : Circuit, C.WellFormed ∧ C.complexMulCount ≤ k ∧ C.complexAddCount ≤ ℓ ∧
    ∀ X ∈ F, ∃ θ, Computes C X θ

/-- A family is purely `(k, ℓ)`-constructible: as `Constructible`, with offset `θ = 0`. -/
def PurelyConstructible (k ℓ : ℕ) (F : Set (Set ℕ)) : Prop :=
  ∃ C : Circuit, C.WellFormed ∧ C.complexMulCount ≤ k ∧ C.complexAddCount ≤ ℓ ∧
    ∀ X ∈ F, Computes C X 0

/-! ### Shaped numbers -/

/-- `N` is shaped for the parameter `T`: `N = 2 ^ z + 2 * dpow u` with `6 ∣ z`, `u > T` and
`u ≡ T (mod 30)`. -/
def IsShaped (T N : ℕ) : Prop :=
  ∃ z u, 6 ∣ z ∧ T < u ∧ u % 30 = T % 30 ∧ N = 2 ^ z + 2 * dpow u

/-- `(t, y)` is a split of `N`: `N = dpow t + y` with `y > 0`, `t > T` and `t ≡ T (mod 30)`. Its
address is `(t - T) / 10`. -/
def IsSplit (T N t y : ℕ) : Prop := N = dpow t + y ∧ 0 < y ∧ T < t ∧ t % 30 = T % 30

/-- The factor `J = 2 ^ (2 ^ T - 1)` of the final dilation. -/
def J (T : ℕ) : ℕ := 2 ^ (2 ^ T - 1)

/-! ### Addresses of a Fractran program -/

namespace Addr

open Cslib.Machines

variable (F : Fractran)

/-- The `i`th fraction of `F`, or `1` past the end. -/
def fr (i : ℕ) : ℚ := F.fractions.getD i 1

/-- The numerator `f i` of the `i`th fraction. -/
def f (i : ℕ) : ℕ := (fr F i).num.natAbs

/-- The denominator `g i` of the `i`th fraction. -/
def g (i : ℕ) : ℕ := (fr F i).den

/-- The prime `2` and the primes dividing a numerator or denominator of `F`. -/
noncomputable def S : Finset ℕ :=
  insert 2 ((Finset.range F.fractions.length).biUnion fun i =>
    (f F i).primeFactors ∪ (g F i).primeFactors)

/-- The product `L` of the numerators. -/
def L : ℕ := ((List.range F.fractions.length).map (f F)).prod

/-- A power of three exceeding every numerator; we take `3 ^ L` (the source takes the least one;
only `Q > f i` and that `Q` is a power of three are used). -/
def Q : ℕ := 3 ^ L F

/-- The modulus `K = 30 Q ∏ f i g i`. -/
def K : ℕ := 30 * Q F * ((List.range F.fractions.length).map fun i => f F i * g F i).prod

/-- The shift `b i = L Q g i / f i`. -/
def b (i : ℕ) : ℕ := L F * Q F * g F i / f F i

/-- The largest shift in `{0, L} ∪ {b i}`. -/
def maxShift : ℕ := max (L F) (((List.range F.fractions.length).map (b F)).foldr max 0)

/-- The parameter `T = 200 + 10 max 𝓑`. -/
def T : ℕ := 200 + 10 * maxShift F

/-- An address: a positive multiple of `3`. -/
def IsAddress (v : ℕ) : Prop := 0 < v ∧ 3 ∣ v

/-- The configuration of `v`: its part made of primes in `S`. -/
noncomputable def config (v : ℕ) : ℕ := ∏ q ∈ S F, q ^ v.factorization q

/-- `v` is clean when its configuration is a power of two. -/
def Clean (v : ℕ) : Prop := ∃ k, config F v = 2 ^ k

/-- The index of the fraction that gives the successor of `v`, if `v` has a successor: the first
fraction whose denominator divides `v`, provided `3 Q ∣ v`. -/
def succIdx (v : ℕ) : Option ℕ :=
  if 3 * Q F ∣ v then F.fractions.findIdx? fun q => q.den ∣ v else none

/-- The successor `f i v / (Q g i)` of `v`, given by the fraction `i = succIdx v`. -/
def succ (v : ℕ) : Option ℕ := (succIdx F v).map fun i => f F i * v / (Q F * g F i)

/-- The residues `R_σ`: numbers `r > T + 5` with `r ≡ σ (mod K)`, for `σ = 1` (`pos = true`) and
`σ = -1` (`pos = false`). -/
def Rset (pos : Bool) : Set ℕ :=
  {r | T F + 5 < r ∧ r % K F = if pos then 1 else K F - 1}

/-- The test `C_σ^N(n)`: some `r ∈ R_σ` divides `n` and `2 ^ (2 ^ r - 1) + 1` divides `N`. -/
def Test (pos : Bool) (N n : ℕ) : Prop :=
  ∃ r ∈ Rset F pos, r ∣ n ∧ 2 ^ (2 ^ r - 1) + 1 ∣ N

/-- An address `v` is `N`-marked when `C_1^N(v)` and `C_{-1}^N(v + L)` hold. -/
def Marked (N v : ℕ) : Prop := IsAddress v ∧ Test F true N v ∧ Test F false N (v + L F)

/-- `v` has an `N`-marked successor. -/
def HasMarkedSucc (N v : ℕ) : Prop := ∃ w, succ F v = some w ∧ Marked F N w

/-- An accepting witness: a shaped `N` all of whose splits `(t, y)`, with address `v`, satisfy
(M1) if every odd prime factor of `y` is `1 mod 4`, then `v` is clean and `N`-marked and has an
`N`-marked successor; and (M2) if `v` is `N`-marked and not clean, then `v` has an `N`-marked
successor. -/
def IsAcceptingWitness (N : ℕ) : Prop :=
  IsShaped (T F) N ∧ ∀ t y, IsSplit (T F) N t y →
    ((∀ p, p.Prime → p ∣ y → p ≠ 2 → p % 4 = 1) →
        Clean F ((t - T F) / 10) ∧ Marked F N ((t - T F) / 10) ∧
          HasMarkedSucc F N ((t - T F) / 10)) ∧
      (Marked F N ((t - T F) / 10) → ¬Clean F ((t - T F) / 10) →
        HasMarkedSucc F N ((t - T F) / 10))

/-- The prime `3` divides no numerator or denominator of `F`. -/
def ThreeFree : Prop := ∀ q ∈ F.fractions, ¬3 ∣ q.num.natAbs ∧ ¬3 ∣ q.den

end Addr

end Cslib.SetCircuit.Hardness
