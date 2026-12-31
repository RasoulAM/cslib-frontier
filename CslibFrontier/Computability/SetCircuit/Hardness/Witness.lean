/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
public import CslibFrontier.Foundations.Computability.KleenePostJump
public import Mathlib.Computability.Partrec
import CslibFrontier.Computability.Machines.Fractran.Halting
import CslibFrontier.Computability.SetCircuit.Hardness.Addresses
import CslibFrontier.Computability.SetCircuit.Hardness.Constructible
import CslibFrontier.Computability.SetCircuit.Hardness.DoublePowerFamilies
import CslibFrontier.Computability.SetCircuit.Hardness.NumberTheory
import CslibFrontier.Computability.SetCircuit.Hardness.Readout
import CslibFrontier.Computability.SetCircuit.Hardness.Realization
import CslibFrontier.Computability.SetCircuit.Hardness.Soundness
import CslibFrontier.Computability.SetCircuit.Hardness.Splits
import CslibFrontier.Computability.SetCircuit.Hardness.Translate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.GCD

/-!
# A witness circuit with two complex multiplications and one complex addition

We prove the hardness direction of Lemma 3.5 of [Anonymous][Anonymous2026SetCircuits], for a
variant over all natural labels: there is a circuit `B` with two complex multiplications and one
complex addition such that the halting problem many-one reduces to
`H_B = {h | h ℕ ∩ I(B) ≠ ∅}`. The source defines `H_B` over positive labels `h` and sends
exceptional nonmembers to a positive label outside `H_B`; here `h` ranges over `ℕ` and those
nonmembers go to `0`, which divides no output of `B` because every output is positive. The
source also states that `H_B` is `Σ₁`-complete and `I(B)` decidable; only the hardness of `H_B`
is proved and needed here.

Fix a Fractran program `F` without the prime `3` whose first-return set the halting problem
reduces to (`Cslib.Machines.Fractran.exists_halting_reduces`, the hardness direction of
Lemma 6.2, whose source statement asserts `Σ₁`-completeness).

* **Lemma 7.4** (`Addr.constructible_acceptingWitness`): the accepting witnesses of `F` form a
  `(2, 1)`-constructible family. The rules (M1) and (M2) on a split `(t, y)` with address `v`
  are a Boolean function of `v mod K` and of the memberships of `y` in finitely many
  `(2, 0)`-constructible sets: the divisor tests `C_σ^N(v + b)` (Lemma 5.4) and the set of
  numbers whose odd prime factors are `1 mod 4` (Lemma 4.7(a)). Proposition 5.2 adds them with
  one complex addition.
* **Lemma 3.5** (`exists_witness`): by Proposition 5.6 and Lemma 5.5, a number
  `h_e = 2 ^ d + 1` with `d = 2 ^ 2 ^ (e + 1) + 1` divides an output of `B` exactly when some
  accepting witness `N = 2 ^ z + 2 dpow u` has `2 ^ (e + 1) ‖ u - T` and
  `z ≡ 2 ^ u + 1 + λ (mod d)`. By soundness (Lemma 7.5) and realization (Lemma 7.6) this
  happens exactly when `e` is in the first-return set. The finitely many `e` with `d ≤ λ + 3`
  are sent to `1` or `0`, which divide some output, respectively none.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.constructible_acceptingWitness`: Lemma 7.4.
* `Cslib.SetCircuit.Hardness.exists_witness`: Lemma 3.5, hardness direction, over all natural
  labels.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open Cslib.Machines
open scoped Pointwise

namespace Addr

variable {F : Fractran}

/-! ### The rules as a Boolean function of finitely many memberships -/

/-- The shifts `0`, `L` and `b i` at which the rules test a split. -/
private def shift (F : Fractran) : Option (Option (Fin F.fractions.length)) → ℕ
  | none => 0
  | some none => L F
  | some (some i) => b F i

/-- The summands `y` of splits that pass the test `C_σ` at `v + c`, by Lemma 5.4. -/
private def testSet (F : Fractran) (pos : Bool) (c : ℕ) : Set ℕ :=
  {y | 2 * (y + dpow (T F - 10 * c)) ∈ dplus (Rset F pos) * V}

/-- The sets whose memberships decide the rules: numbers all of whose odd prime factors are
`1 mod 4`, and the tests at all shifts. -/
private def ruleSet (F : Fractran) :
    Option (Bool × Option (Option (Fin F.fractions.length))) → Set ℕ
  | none => V \ (Q3 * V)
  | some (pos, j) => testSet F pos (shift F j)

/-- The rules (M1) and (M2) in terms of the residue `κ` of the address and the memberships `m`. -/
private def rule (F : Fractran) (κ : ℕ)
    (m : Option (Bool × Option (Option (Fin F.fractions.length))) → Prop) : Prop :=
  (m none → Clean F (κ + K F) ∧ (m (some (true, none)) ∧ m (some (false, some none))) ∧
      ∃ i : Fin F.fractions.length, succIdx F (κ + K F) = some i.val ∧
        m (some (true, none)) ∧ m (some (false, some (some i)))) ∧
    ((m (some (true, none)) ∧ m (some (false, some none))) → ¬Clean F (κ + K F) →
      ∃ i : Fin F.fractions.length, succIdx F (κ + K F) = some i.val ∧
        m (some (true, none)) ∧ m (some (false, some (some i))))

private theorem le_foldr_max {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

private theorem shift_le (j : Option (Option (Fin F.fractions.length))) :
    shift F j ≤ maxShift F := by
  rcases j with _ | _ | i
  · exact Nat.zero_le _
  · exact le_max_left _ _
  · exact le_max_of_le_right
      (le_foldr_max (List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩))

private theorem T_even : Even (T F) := ⟨100 + 5 * maxShift F, by unfold T; ring⟩

private theorem mem_testSet_iff {N t y c : ℕ} (pos : Bool) (hN : IsShaped (T F) N)
    (hs : IsSplit (T F) N t y) (hc : c ≤ maxShift F) :
    y ∈ testSet F pos c ↔ Test F pos N ((t - T F) / 10 + c) :=
  (split_tests (R := Rset F pos) T_even (by unfold T; omega)
    (fun r hr => ⟨hr.1, Nat.Coprime.coprime_dvd_right
      ((by norm_num : 10 ∣ 30).trans (thirty_dvd_K F)) (coprime_K_of_mem_Rset hr)⟩)
    (by unfold T; omega) hN hs).2

private theorem mem_good_iff {N t y : ℕ} (hN : IsShaped (T F) N) (hs : IsSplit (T F) N t y) :
    y ∈ V \ (Q3 * V) ↔ ∀ p, p.Prime → p ∣ y → p ≠ 2 → p % 4 = 1 := by
  have hyV : y ∈ V := by
    refine ⟨hs.2.1, ?_⟩
    obtain ⟨z, u, hz6, hTu, hu30, rfl⟩ := hN
    obtain ⟨hNt, -, hTt, ht30⟩ := hs
    have hTe := Nat.even_iff.1 (T_even (F := F))
    have h1 := two_pow_mod_seven ((by norm_num : 3 ∣ 6).trans hz6)
    have h2 := dpow_mod_seven (n := u) (Nat.even_iff.2 (by omega))
    have h3 := dpow_mod_seven (n := t) (Nat.even_iff.2 (by omega))
    omega
  rw [Set.mem_sdiff, notMem_Q3_mul_V_iff hyV]
  exact and_iff_right hyV

private theorem rule_iff (h3 : ThreeFree F) {N t y : ℕ} (hN : IsShaped (T F) N)
    (hs : IsSplit (T F) N t y) :
    rule F (((t - T F) / 10) % K F) (fun j => y ∈ ruleSet F j) ↔
      ((∀ p, p.Prime → p ∣ y → p ≠ 2 → p % 4 = 1) →
          Clean F ((t - T F) / 10) ∧ Marked F N ((t - T F) / 10) ∧
            HasMarkedSucc F N ((t - T F) / 10)) ∧
        (Marked F N ((t - T F) / 10) → ¬Clean F ((t - T F) / 10) →
          HasMarkedSucc F N ((t - T F) / 10)) := by
  set v := (t - T F) / 10 with hvdef
  have hTt := hs.2.2
  have hv : IsAddress v := ⟨by omega, by omega⟩
  have hK3 : 3 ∣ K F := (by norm_num : 3 ∣ 30).trans (thirty_dvd_K F)
  have hv' : IsAddress (v % K F + K F) :=
    ⟨by have := K_pos F; omega, dvd_add ((Nat.dvd_mod_iff hK3).2 hv.2) hK3⟩
  have hmod : Nat.ModEq (K F) (v % K F + K F) v := by
    simp only [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
  have htest : ∀ pos j, y ∈ ruleSet F (some (pos, j)) ↔ Test F pos N (v + shift F j) :=
    fun pos j => mem_testSet_iff pos hN hs (shift_le j)
  have hmarked : (y ∈ ruleSet F (some (true, none)) ∧ y ∈ ruleSet F (some (false, some none)))
      ↔ Marked F N v := by
    rw [htest, htest]
    simp only [shift, Nat.add_zero, Marked, hv, true_and]
  have hsucc : (∃ i : Fin F.fractions.length, succIdx F (v % K F + K F) = some i.val ∧
      y ∈ ruleSet F (some (true, none)) ∧ y ∈ ruleSet F (some (false, some (some i)))) ↔
      HasMarkedSucc F N v := by
    rw [succIdx_eq_of_modEq hmod]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      obtain ⟨-, hw⟩ := succ_of_succIdx h3 hi
      refine ⟨_, hw, (marked_succ_iff h3 hv hi hw).2 ⟨?_, ?_⟩⟩
      · simpa only [shift, Nat.add_zero] using (htest true none).1 h1
      · simpa only [shift] using (htest false (some (some i))).1 h2
    · rintro ⟨w, hw, hm⟩
      cases hi : succIdx F v with
      | none => simp [succ, hi] at hw
      | some i =>
        have hlt := (succIdx_spec F hi).2.1
        obtain ⟨h1, h2⟩ := (marked_succ_iff h3 hv hi hw).1 hm
        exact ⟨⟨i, hlt⟩, rfl, (htest true none).2 (by simpa only [shift, Nat.add_zero] using h1),
          (htest false (some (some ⟨i, hlt⟩))).2 (by simpa only [shift] using h2)⟩
  have hgood : y ∈ ruleSet F none ↔ ∀ p, p.Prime → p ∣ y → p ≠ 2 → p % 4 = 1 :=
    mem_good_iff hN hs
  simp only [rule]
  rw [hgood, clean_iff_of_modEq hv' hv hmod, hmarked, hsucc]

/-! ### Lemma 7.4 -/

/-- **Lemma 7.4** (constructibility). For a Fractran program in which `3` divides no numerator
or denominator, the set of accepting witnesses is `(2, 1)`-constructible. -/
theorem constructible_acceptingWitness (h3 : ThreeFree F) :
    Constructible 2 1 {{N | IsAcceptingWitness F N}} := by
  classical
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hR : ∀ pos : Bool,
      {r | T F + 5 < r ∧ r % K F = (if pos then 1 else K F - 1) % K F} = Rset F pos := by
    intro pos
    ext r
    cases pos <;> simp only [Rset, Bool.false_eq_true, ite_false, ite_true, Set.mem_ofPred_eq,
      Nat.mod_eq_of_lt (show K F - 1 < K F by omega), Nat.mod_eq_of_lt (show 1 < K F by omega)]
  have h0 : Constructible 2 0
      ({Pow, PP, Q3 * V} ∪ Set.range fun pos => dplus (Rset F pos) * V) := by
    have := (purelyConstructible_Pow_PP_Q3_dplus (fun _ : Bool => T F + 5) (fun _ => K F)
      (fun pos => if pos then 1 else K F - 1) (fun _ => by omega) (fun _ => K_pos F)).constructible
    simpa only [hR] using this
  have h1 := h0.union_range (f := ruleSet F) fun j G hG hG' => by
    rcases j with _ | ⟨pos, j⟩
    · have hV := hG'.insert_of_ultimatelyPeriodic ultimatelyPeriodic_V
      have hQ : Q3 * V ∈ insert V G := Set.mem_insert_of_mem _ (hG (by simp))
      have := hV.insert_setOf (Y := fun b : Bool => if b then V else Q3 * V)
        (fun b => by cases b <;> simp [hQ]) (fun m => m true ∧ ¬m false)
      refine this.subset ?_
      rintro X (rfl | hX)
      · left
        ext y
        simp [ruleSet, Set.mem_sdiff]
      · exact Or.inr (Or.inr hX)
    · have hX : dplus (Rset F pos) * V ∈ G := hG (Or.inr ⟨pos, rfl⟩)
      have := hG'.insert_preimage hX (a := 2) ⟨1, 0, by norm_num⟩
        (2 * dpow (T F - 10 * shift F j) : ℤ)
      refine this.subset ?_
      rintro X (rfl | hX)
      · left
        ext y
        simp only [ruleSet, testSet, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hy
          exact ⟨_, hy, by push_cast; ring⟩
        · rintro ⟨x, hx, hxy⟩
          have : x = 2 * (y + dpow (T F - 10 * shift F j)) := by omega
          rwa [← this]
      · exact Or.inr hX
  have hPow : Pow ∈ ({Pow, PP, Q3 * V} ∪ Set.range fun pos => dplus (Rset F pos) * V) ∪
      Set.range (ruleSet F) := Or.inl (Or.inl (by simp))
  have hPP : PP ∈ ({Pow, PP, Q3 * V} ∪ Set.range fun pos => dplus (Rset F pos) * V) ∪
      Set.range (ruleSet F) := Or.inl (Or.inl (by simp))
  let e := Fintype.equivFin (Option (Bool × Option (Option (Fin F.fractions.length))))
  have h2 := h1.insert_rulesOnSplits (T := T F) (K := K F) hPow hPP
    (Y := ruleSet F ∘ e.symm) (fun i => Or.inr ⟨e.symm i, rfl⟩) (K_pos F)
    ((by norm_num : 3 ∣ 30).trans (thirty_dvd_K F)) (fun κ m => rule F κ fun j => m (e j))
  refine h2.subset (Set.singleton_subset_iff.2 (Or.inl (Set.ext fun N => ?_)))
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hS, hall⟩
    exact ⟨hS, fun t y hs => (rule_iff h3 hS hs).2 (hall t y hs)⟩
  · rintro ⟨hS, hall⟩
    exact ⟨hS, fun t y hs => (rule_iff h3 hS hs).1 (hall t y hs)⟩

end Addr

/-! ### Lemma 3.5 -/

/-- The `2`-adic valuation of `n / 10` for `10 ∣ n` with `2 ^ (e + 1) ‖ n`. -/
private theorem factorization_div_ten {n e : ℕ} (hn : 10 ∣ n) (hn0 : 0 < n)
    (h1 : 2 ^ (e + 1) ∣ n) (h2 : ¬2 ^ (e + 2) ∣ n) : (n / 10).factorization 2 = e := by
  obtain ⟨m, rfl⟩ := hn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have hcop : ∀ k, Nat.Coprime (2 ^ k) 5 := fun k => Nat.Coprime.pow_left k (by norm_num)
  have h10 : ∀ k, 2 ^ (k + 1) ∣ 10 * m ↔ 2 ^ k ∣ m := fun k => by
    rw [show 10 * m = 2 * (5 * m) by ring, pow_succ', Nat.mul_dvd_mul_iff_left (by norm_num),
      (hcop k).dvd_mul_left]
  have he : e ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).1 ((h10 e).1 h1)
  have he' : ¬e + 1 ≤ m.factorization 2 := fun h =>
    h2 ((h10 (e + 1)).2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).2 h))
  omega

/-- **Lemma 3.5** (hardness direction, over all natural labels). There is a well-formed circuit
`B` with two complex multiplications and one complex addition, and a computable `h`, such that
`c` is in the halting problem exactly when some element of `I(B)` is a multiple of `h c`. Unlike
the source, which uses positive labels, `h` may take the value `0` on nonmembers; `0` divides no
element of `I(B)`, since all of them are positive. -/
theorem exists_witness :
    ∃ B : Circuit, B.WellFormed ∧ B.complexMulCount ≤ 2 ∧ B.complexAddCount ≤ 1 ∧
      ∃ h : ℕ → ℕ, Computable h ∧
        ∀ c, c ∈ Nat.RecursiveIn.KleenePost.halting ↔ ∃ x ∈ B.eval, h c ∣ x := by
  classical
  obtain ⟨F, h3, g, hg, hgE⟩ := Fractran.exists_halting_reduces
  obtain ⟨B, hB, hk, hl, D, hD, lam, -, h4, hlam, hBe⟩ :=
    exists_circuit_eval_eq_image_J (T := Addr.T F) (Addr.constructible_acceptingWitness h3) 0
  have hT1 : 1 ≤ Addr.T F := by unfold Addr.T; omega
  -- outputs are positive
  have hpos : ∀ x ∈ B.eval, 0 < x := by
    rw [hBe]
    rintro _ ⟨N, -, rfl⟩
    have : 2 ^ 4 ≤ 2 ^ lam := Nat.pow_le_pow_right (by norm_num) h4
    exact Nat.mul_pos hD.pos (by omega)
  -- realization: every element of the first-return set gives an output
  have hreal : ∀ e ∈ F.firstReturnSet, ∃ z u,
      2 ^ z + 2 * dpow u ∈ {N | Addr.IsAcceptingWitness F N} ∧ Even z ∧ Addr.T F < u ∧
        (2 ^ (e + 1) ∣ u - Addr.T F ∧ ¬2 ^ (e + 2) ∣ u - Addr.T F) ∧
        z ≡ 2 ^ u + 1 + lam [MOD 2 ^ 2 ^ (e + 1) + 1] := by
    intro e hE
    obtain ⟨z, u, hW, hdiv, hz⟩ := Addr.exists_acceptingWitness h3 hE lam
    obtain ⟨z', u', hz', hTu, -, hN'⟩ := hW.1
    obtain ⟨rfl, rfl⟩ := shaped_exponents_eq hz' (by omega) hN'
    exact ⟨z, u, hW, even_iff_two_dvd.2 ((by norm_num : 2 ∣ 6).trans hz'), hTu, hdiv, hz⟩
  have hkey : ∀ e, lam + 3 < 2 ^ 2 ^ (e + 1) + 1 →
      ((∃ x ∈ B.eval, 2 ^ (2 ^ 2 ^ (e + 1) + 1) + 1 ∣ x) ↔ e ∈ F.firstReturnSet) := by
    intro e he
    constructor
    · rintro ⟨x, hx, hdx⟩
      rw [hBe] at hx
      obtain ⟨N, hN, rfl⟩ := hx
      have hdx' := ((coprime_two_pow_add_one_of_admissible (by omega) hD).dvd_mul_left).1 hdx
      obtain ⟨z, u, hz6, hTu, hu30, rfl⟩ := hN.1
      have hcond := (dvd_J_mul_add_iff hT1 h4 hlam rfl he
        (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 6).trans hz6)) hTu).1 hdx'
      obtain ⟨m, hm⟩ := Addr.reaches₁_of_isAcceptingWitness h3 hN rfl
      rw [factorization_div_ten (by omega) (by omega) hcond.1.1 hcond.1.2] at hm
      exact (Fractran.mem_firstReturnSet _).2 ⟨m, hm⟩
    · intro hE
      obtain ⟨z, u, hW, hz, hTu, hdiv, hzmod⟩ := hreal e hE
      refine ⟨_, by rw [hBe]; exact ⟨_, hW, rfl⟩, Dvd.dvd.mul_left ?_ D⟩
      exact (dvd_J_mul_add_iff hT1 h4 hlam rfl he hz hTu).2 ⟨hdiv, hzmod⟩
  let l : List ℕ := (List.range (lam + 3)).map fun e => if e ∈ F.firstReturnSet then 1 else 0
  let hfun : ℕ → ℕ := fun e =>
    if lam + 3 < 2 ^ 2 ^ (e + 1) + 1 then 2 ^ (2 ^ 2 ^ (e + 1) + 1) + 1 else l.getD e 0
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hd : Primrec fun e : ℕ => 2 ^ 2 ^ (e + 1) + 1 :=
    Primrec.nat_add.comp (hpow.comp (Primrec.const 2)
      (hpow.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.id (Primrec.const 1))))
      (Primrec.const 1)
  have hh : Primrec hfun :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const _) hd)
      (Primrec.nat_add.comp (hpow.comp (Primrec.const 2) hd) (Primrec.const 1))
      ((Primrec.list_getD 0).comp (Primrec.const l) Primrec.id)
  refine ⟨B, hB, hk, hl, hfun ∘ g, hh.to_comp.comp hg, fun c => ?_⟩
  rw [hgE c, Function.comp_apply]
  by_cases hbig : lam + 3 < 2 ^ 2 ^ (g c + 1) + 1
  · simp only [hfun, hbig, ite_true]
    exact (hkey _ hbig).symm
  · have hlt : g c < lam + 3 := by
      have h1 := Nat.lt_two_pow_self (n := g c + 1)
      have h2 := Nat.lt_two_pow_self (n := 2 ^ (g c + 1))
      omega
    simp only [hfun, hbig, ite_false, l, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some]
    split_ifs with hE
    · obtain ⟨z, u, hW, -⟩ := hreal _ hE
      exact iff_of_true hE ⟨_, by rw [hBe]; exact ⟨_, hW, rfl⟩, one_dvd _⟩
    · refine iff_of_false hE ?_
      rintro ⟨x, hx, h0⟩
      exact (hpos x hx).ne' (Nat.eq_zero_of_zero_dvd h0)

end Cslib.SetCircuit.Hardness
