/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.NP.Image
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Foundations.Data.BitString.List.LeastBinary
import CslibFrontier.Computability.Complexity.Classes.HardTable
import CslibFrontier.Computability.Complexity.Classes.HardTable.Sigma3
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Foundations.Data.Nat.Log
import Cslib.Foundations.Data.Nat.Asymptotics

/-!
# Kannan's theorem

For every `k`, some language in `Σ₂ ∩ Π₂` has no circuits of size `O(n ^ k)`: it lies in no class
`SIZE (c (n + 1) ^ k)` (`Cslib.Complexity.exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE`). This
is Kannan's statement, Theorem 2 of the technical memo [Kannan][Kannan1981] (p. 5); the journal
version is [Kannan][Kannan1982]. The weaker `Σ₂` form
(`Cslib.Complexity.exists_mem_SigmaP_two_notMem_SIZE`) is set as an exercise in
[Arora and Barak, Chapter 6][AroraBarak09]. Size counts gates, as in `Cslib.Circuits.Boolean.SIZE`.

Kannan's language (`Cslib.Complexity.Kannan.language`) is first built in `Σ₃`. At input length
`n`, let `m = (k + 3) (⌊log₂ (n + 1)⌋ + 1)`; the language evaluates, on the first `m` bits of the
input, the function of the first truth table on `m` inputs, in lexicographic order, that needs
more than `(n + 1) ^ (k + 1)` gates. Shannon's counting argument provides such tables at all
large lengths. Fixing the inputs after the first `m` to `false` turns the slice of the language
at length `n` into the hard function and adds at most two gates, so the language is in no
`SIZE (c (n + 1) ^ k)` (`Cslib.Complexity.Kannan.language_notMem_SIZE`). A truth table has at
most `2 ^ (k + 3) (n + 1) ^ (k + 3)` bits and the MCSP verifier checks circuits for it in
polynomial time, so a `Σ₃` verifier guesses the table `T`, then for every table `T'` and every
circuit `c` of at most `(n + 1) ^ (k + 1)` gates guesses such a circuit `c'`, and checks that `c`
does not compute `T`, that `c'` computes `T'` if `T'` comes before `T`, and that `T` gives `true`
on the input (`Cslib.Complexity.Kannan.language_mem_SigmaP_three`).

The theorem splits on whether `SAT` has circuits of polynomial size. If some language in `P/poly`
has preimage `SAT` under `encCNF`, the Karp–Lipton theorem
(`Cslib.Complexity.PH_eq_SigmaP_two_of_SAT`) collapses the polynomial hierarchy to `Σ₂`, so
Kannan's language is in `Σ₂`; so is its complement, which is in `Π₃`, so the language is also in
`Π₂`. Otherwise the encodings of the satisfiable formulas, a problem in `NP ⊆ Σ₂ ∩ Π₂`
(`Cslib.Complexity.image_SAT_mem_NP`), have no circuits of polynomial size at all. The proof does
not say which of the two languages witnesses the theorem.

## Main definitions

* `Cslib.Complexity.Kannan.language`: a language in `Σ₃` without circuits of size `O(n ^ k)`.

## Main results

* `Cslib.Complexity.Kannan.language_notMem_SIZE`: Kannan's language has no circuits of size
  `O(n ^ k)`.
* `Cslib.Complexity.Kannan.eventually_lt_complexity_slice`: its slices need more than
  `(n + 1) ^ k` gates at all large lengths.
* `Cslib.Complexity.Kannan.language_mem_SigmaP_three`: Kannan's language is in `Σ₃`, hence in
  `PSPACE` (`Cslib.Complexity.Kannan.language_mem_PSPACE`).
* `Cslib.Complexity.Kannan.image_SAT_notMem_SIZE_of_not_mem_PPolyOn`: if `SAT ∉ P/poly`, then
  `encCNF '' SAT` has no circuits of size `O(n ^ k)`.
* `Cslib.Complexity.exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE`: **Kannan's theorem**, for
  every `k` some language in `Σ₂ ∩ Π₂` has no circuits of size `O(n ^ k)`.
* `Cslib.Complexity.exists_mem_SigmaP_two_notMem_SIZE`: its `Σ₂` form.

## References

* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*, technical memo
  MIT/LCS/TM-205][Kannan1981]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM Filter

namespace Kannan

/-! ### Parameters -/

/-- The number of inputs of the hard functions at input length `n`. -/
def arity (k n : ℕ) : ℕ := (k + 3) * (Nat.log 2 (n + 1) + 1)

/-- The number of gates that the hard functions at input length `n` exceed. -/
def threshold (k n : ℕ) : ℕ := (n + 1) ^ (k + 1)

private theorem two_pow_arity (k n : ℕ) : 2 ^ arity k n = (2 ^ (Nat.log 2 (n + 1) + 1)) ^
    (k + 3) := by
  rw [arity, Nat.mul_comm, pow_mul]

private theorem two_pow_arity_le (k n : ℕ) : 2 ^ arity k n ≤ 2 ^ (k + 3) * (n + 1) ^ (k + 3) := by
  rw [two_pow_arity, ← Nat.mul_pow, pow_succ 2 (Nat.log 2 (n + 1)), Nat.mul_comm _ 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))) _

private theorem lt_two_pow_arity (k n : ℕ) : (n + 1) ^ (k + 3) < 2 ^ arity k n := by
  rw [two_pow_arity]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) _) (by omega)

private theorem arity_le (k n : ℕ) : arity k n ≤ (k + 3) * (n + 1) :=
  Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero n)))

/-- The hard functions have enough inputs for `2 ^ m / m` to exceed the threshold. -/
private theorem threshold_mul_arity_lt {k n : ℕ} (hn : k + 3 ≤ n + 1) :
    threshold k n * arity k n < 2 ^ arity k n := by
  refine lt_of_le_of_lt ?_ (lt_two_pow_arity k n)
  calc threshold k n * arity k n ≤ (n + 1) ^ (k + 1) * ((n + 1) * (n + 1)) :=
        Nat.mul_le_mul_left _ ((arity_le k n).trans (Nat.mul_le_mul_right _ hn))
    _ = (n + 1) ^ (k + 3) := by ring

private theorem le_arity (k n : ℕ) : Nat.log 2 (n + 1) + 1 ≤ arity k n :=
  Nat.le_mul_of_pos_left _ (by omega)

/-- The hard functions eventually have no more inputs than the instance. -/
private theorem eventually_arity_le (k : ℕ) : ∀ᶠ n in atTop, arity k n ≤ n := by
  filter_upwards [Nat.eventually_mul_log_le (2 * (k + 3)) one_lt_two, eventually_ge_atTop 4]
    with n hn h4
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := Nat.log_add_one_le 2 n
  have h2 : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  calc arity k n ≤ (k + 3) * (Nat.log 2 n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 * (k + 3) * Nat.log 2 n := by nlinarith
    _ ≤ n := hn

/-- The hard functions eventually have at least `N` inputs. -/
private theorem eventually_le_arity (k N : ℕ) : ∀ᶠ n in atTop, N ≤ arity k n := by
  filter_upwards [eventually_ge_atTop (2 ^ N)] with n hn
  have : N ≤ Nat.log 2 (n + 1) := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  exact this.trans ((Nat.le_succ _).trans (le_arity k n))

/-! ### Hard truth tables -/

/-- `T` is a truth table on `arity k n` inputs whose function needs more than `threshold k n`
gates. -/
def IsHard (k n : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ arity k n ∧
    threshold k n < complexity interpretation (single (MCSP.tableFunction (arity k n) T))

/-- **Kannan's language**: the words `x` whose first `arity k x.length` bits, as an input of the
first hard truth table, give `true`. The slices at the lengths without hard truth tables are
empty. -/
def language (k : ℕ) : Language Bool :=
  {x | ∃ T, BitString.IsLeastBinary (IsHard k x.length) T ∧
    MCSP.tableValue T (x.take (arity k x.length)) = true}

/-- **Shannon's counting argument**: hard truth tables exist at all large lengths. -/
theorem eventually_exists_isHard (k : ℕ) : ∀ᶠ n in atTop, ∃ T, IsHard k n T := by
  obtain ⟨N, hN⟩ := Shannon.lt_complexity
  filter_upwards [eventually_le_arity k (max N 1), eventually_ge_atTop (k + 2)] with n hm hn
  obtain ⟨f, hf⟩ := hN (arity k n) (le_of_max_le_left hm)
  refine ⟨List.ofFn (MCSP.truthTable _ f), by simp, ?_⟩
  rw [MCSP.tableFunction_ofFn_truthTable]
  have hm0 : (0 : ℝ) < arity k n := by exact_mod_cast le_of_max_le_right hm
  have hdiv : (threshold k n : ℝ) < 2 ^ arity k n / arity k n :=
    (lt_div_iff₀ hm0).mpr (by exact_mod_cast threshold_mul_arity_lt (by omega))
  exact_mod_cast hdiv.trans hf

/-! ### The circuit lower bound -/

/-- The slices of Kannan's language need more than `threshold k n - 2` gates where a hard truth
table exists on at most `n` inputs. -/
private theorem threshold_lt_complexity_slice {k n : ℕ} {T : List Bool}
    (hT : BitString.IsLeastBinary (IsHard k n) T) (hm : arity k n ≤ n) :
    threshold k n < complexity interpretation (single ((language k).slice n)) + 2 :=
  hT.1.2.trans_le (complexity_tableFunction_le_slice_firstHardTable
    (m := arity k) (fun _ => Iff.rfl) (fun _ h => h.1) hT hm)

/-- **Kannan's language has no circuits of size `O(n ^ k)`.** -/
theorem language_notMem_SIZE (k c : ℕ) : language k ∉ SIZE fun n => c * (n + 1) ^ k := by
  intro hL
  obtain ⟨n, ⟨T, hT⟩, hm, hc⟩ := ((eventually_exists_isHard k).and
    ((eventually_arity_le k).and (eventually_ge_atTop (c + 2)))).exists
  obtain ⟨T, hT⟩ := BitString.exists_isLeastBinary ⟨T, hT⟩
  have hlt := threshold_lt_complexity_slice hT hm
  have hle := hL n
  have hpow : (c + 3) * (n + 1) ^ k ≤ threshold k n := by
    rw [threshold, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- **Kannan's language is hard at all large lengths**: its slices need more than `(n + 1) ^ k`
gates for every large `n`. -/
theorem eventually_lt_complexity_slice (k : ℕ) :
    ∀ᶠ n in atTop, (n + 1) ^ k < complexity interpretation (single ((language k).slice n)) := by
  filter_upwards [eventually_exists_isHard k, eventually_arity_le k] with n hT hm
  obtain ⟨T, hT⟩ := BitString.exists_isLeastBinary hT
  have hlt := threshold_lt_complexity_slice hT hm
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have hn : 4 ≤ n + 1 := by
    have h3 : k + 3 ≤ arity k n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hle : (n + 1) ^ k + 2 ≤ threshold k n := by
    rw [threshold, pow_succ]
    nlinarith
  omega

/-! ### The `Σ₃` verifier -/

/-- The length of the blocks holding truth tables. -/
def tableBound (k n : ℕ) : ℕ := 2 ^ (k + 3) * (n + 1) ^ (k + 3)

/-- The length of the blocks holding circuits. -/
private def certBound (k n : ℕ) : ℕ := certLength ((k + 3) * (n + 1)) ((n + 1) ^ (k + 1))

private theorem certLength_le_certBound (k n : ℕ) :
    certLength (arity k n) (MCSP.budget (arity k n) (threshold k n)) ≤ certBound k n := by
  have hm := arity_le k n
  have hs : MCSP.budget (arity k n) (threshold k n) ≤ (n + 1) ^ (k + 1) := Nat.min_le_left _ _
  unfold certBound certLength
  gcongr

/-- The polynomial `tableBound`. -/
noncomputable def tablePoly (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (2 ^ (k + 3)) * (Polynomial.X + 1) ^ (k + 3)

/-- The polynomial `certBound`. -/
private noncomputable def certPoly (k : ℕ) : Polynomial ℕ :=
  (Polynomial.X + 1) ^ (k + 1) + (Polynomial.C (k + 3) * (Polynomial.X + 1) +
    (Polynomial.X + 1) ^ (k + 1)) + (Polynomial.X + 1) ^ (k + 1) *
      (3 + 2 * (Polynomial.C (k + 3) * (Polynomial.X + 1) + (Polynomial.X + 1) ^ (k + 1)))

@[simp] theorem eval_tablePoly (k n : ℕ) : (tablePoly k).eval n = tableBound k n := by
  simp [tablePoly, tableBound]

private theorem eval_certPoly (k n : ℕ) : (certPoly k).eval n = certBound k n := by
  simp [certPoly, certBound, certLength]

/-- **Kannan's language is in `Σ₃`.** -/
theorem language_mem_SigmaP_three (k : ℕ) :
    (language k : Set (List Bool)) ∈ SigmaP 3 encBits := by
  open ComputableInPolyTime in
  exact firstHardSigma3_mem_SigmaP_three
    (enc := encBits)
    (chk := fun _ => true)
    (tableLen := fun x => 2 ^ arity k x.length)
    (tablePoly := tablePoly k) (certPoly := certPoly k)
    (proj := fun x => x.take (arity k x.length))
    (refuter := fun x T c => MCSP.tableVerifier ((T, threshold k x.length), c))
    (Hard := fun x T => IsHard k x.length T)
    (fun x => by simp [language])
    (const true)
    (binary_to_unary_bounded (by polytime [arity]) (by polytime) fun x =>
      two_pow_arity_le k x.length)
    (by polytime [arity])
    (fun hT hc =>
      MCSP.computableInPolyTime_tableVerifier.comp'
        ((hT.prod (by polytime [threshold])).prod hc))
    (fun x _ => by
      simpa [encBits_apply, eval_tablePoly, tableBound] using two_pow_arity_le k x.length)
    (fun _ _ _ h => h.1)
    (fun _ _ _ _ hlen hV hH =>
      absurd (MCSP.complexity_le_of_tableVerifier hlen hV) (not_le.2 hH.2))
    (fun x T _ hlen hnot => by
      have heasy : complexity interpretation
          (single (MCSP.tableFunction (arity k x.length) T)) ≤ threshold k x.length :=
        not_lt.1 fun h => hnot ⟨hlen, h⟩
      obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hlen heasy
      refine ⟨u, ?_, hV⟩
      rw [encBits_apply, eval_certPoly]
      exact hu.trans_le (certLength_le_certBound k x.length))

/-- **Kannan's language is in `PSPACE`**, since `Σ₃ ⊆ PSPACE`. -/
theorem language_mem_PSPACE (k : ℕ) : (language k : Set (List Bool)) ∈ PSPACE encBits :=
  SigmaP_subset_PSPACE 3 (language_mem_SigmaP_three k)

/-- If `SAT` has no polynomial-size circuits, then the bitstring encodings of satisfiable formulas
have no circuits of size `O(n ^ k)` for any `k`. -/
theorem image_SAT_notMem_SIZE_of_not_mem_PPolyOn (hSAT : SAT ∉ PPolyOn encCNF) (k c : ℕ) :
    (encCNF '' SAT : Language Bool) ∉ SIZE fun n => c * (n + 1) ^ k := fun hc =>
  hSAT ⟨encCNF '' SAT, mem_PPoly_iff_exists_mem_SIZE.2 ⟨max c k, SIZE_mono (fun n =>
    Nat.mul_le_mul (le_max_left c k) (Nat.pow_le_pow_right n.succ_pos (le_max_right c k))) hc⟩,
    fun _ => encCNF.injective.mem_set_image.symm⟩

end Kannan

/-! ### Kannan's theorem -/

open Kannan in
/-- **Kannan's theorem**: for every `k`, some language in `Σ₂ ∩ Π₂` has no circuits of size
`O(n ^ k)`, that is, lies in no class `SIZE (c (n + 1) ^ k)` ([Kannan][Kannan1981], Theorem 2,
p. 5; [Kannan][Kannan1982]). If some language in `P/poly` has preimage `SAT` under `encCNF`, the
Karp–Lipton theorem collapses the polynomial hierarchy to `Σ₂`, so Kannan's language, in `Σ₃`, and
its complement, in `Π₃`, are both in `Σ₂`; otherwise the encodings of the satisfiable formulas, in
`NP ⊆ Σ₂ ∩ Π₂`, have no circuits of polynomial size. -/
theorem exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ SigmaP 2 encBits ∩ PiP 2 encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  by_cases hSAT : SAT ∈ PPolyOn encCNF
  · have hPH := PH_eq_SigmaP_two_of_SAT (enc := encBits) hSAT
    have h₃ := language_mem_SigmaP_three k
    have hcompl : (language k : Set (List Bool))ᶜ ∈ SigmaP 2 encBits := by
      rw [← hPH]
      exact PiP_subset_PH 3 (compl_mem_PiP_of_mem_SigmaP h₃)
    refine ⟨language k, ⟨?_, compl_mem_SigmaP_iff.mp hcompl⟩, language_notMem_SIZE k⟩
    rw [← hPH]
    exact SigmaP_subset_PH 3 h₃
  · have hNP : encCNF '' SAT ∈ SigmaP 1 encBits := SigmaP_one ▸ image_SAT_mem_NP
    exact ⟨encCNF '' SAT, ⟨SigmaP_mono (by norm_num : 1 ≤ 2) hNP, SigmaP_subset_PiP_succ 1 hNP⟩,
      image_SAT_notMem_SIZE_of_not_mem_PPolyOn hSAT k⟩

/-- **Kannan's theorem, `Σ₂` form**: for every `k`, some language in `Σ₂` has no circuits of size
`O(n ^ k)`. This form is set as an exercise in [Arora and Barak, Chapter 6][AroraBarak09]; Kannan's
own statement is `Cslib.Complexity.exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE`. -/
theorem exists_mem_SigmaP_two_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ SigmaP 2 encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k :=
  let ⟨L, hL, hS⟩ := exists_mem_SigmaP_two_inter_PiP_two_notMem_SIZE k
  ⟨L, hL.1, hS⟩

end Cslib.Complexity
