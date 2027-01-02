/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Tests for Concrete Blum-Goldwasser Security and Breaks

Exercises the concrete declarations in
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Security` (`eval_gameOn_blumGoldwasser`,
`bgIdealPadGame`, `advantage_gameOn_bgIdealPadGame_le`, `advantage_blumGoldwasser_le`) and
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete`, including concrete `< 1` bounds on an
explicit `4`-bit Blum modulus (`p = 11`, `q = 19`) at `n = 4, k = 0` and for arbitrary `n` via
`Nat.forall_exists_prime_gt_and_modEq`, `k = 0` sharpness and `0`-query fixed-modulus breaks on
`N = 21` and `N = 77`, zero-advantage verification for `partialStateOneAdv` on `N = 21` at `n = 0`,
and validation and seed-sampling regression checks for `decrypt`, `decryptNat`, and `encrypt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBlumGoldwasser

open Cslib Cslib.Crypto Cslib.Crypto.BlumGoldwasser Cslib.Crypto.Encryption
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d21 : BlumDesc where
  p := 3
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private def d77 : BlumDesc where
  p := 7
  q := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private def d11_19 : BlumDesc where
  p := 11
  q := 19
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private noncomputable def constGen21 : ℕ → ProbComp BlumDesc := fun _ => pure d21

private noncomputable def constGen77 : ℕ → ProbComp BlumDesc := fun _ => pure d77

private noncomputable def constGen11_19 : ℕ → ProbComp BlumDesc := fun _ => pure d11_19

private def queryWithin : ℕ → ℕ → WordAdversary → Prop :=
  fun _ q A => ∀ m x s ct, (A.choose m x).IsQueryBounded q ∧ (A.guess m s ct).IsQueryBounded q

/-! ### 1. Concrete `n = 4` numerical bounds and `Nat.forall_exists_prime_gt_and_modEq` family -/

private def constFalseAdv (k : ℕ) : WordAdversary where
  choose := fun _ _ => pure
    { msg₀ := List.replicate k false, msg₁ := List.replicate k true, state := [] }
  guess := fun _ _ _ => pure false

example :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages 0) (keyGen constGen11_19) encrypt
        (constFalseAdv 0) true 4))
      (bgIdealPadGame 0 constGen11_19 (constFalseAdv 0) 4) ≤ 5 / 16 ∧
    Encryption.advantage
      (gameOn (validMessages 0) (keyGen constGen11_19) encrypt (constFalseAdv 0)) 4 ≤ 5 / 8 ∧
    (5 / 8 : ℝ≥0) < 1 := by
  have hsize4 : ∀ d ∈ (ProbComp.eval (constGen11_19 4)).support,
      4 ≤ d.p.size ∧ 4 ≤ d.q.size := by
    intro d hd
    simp only [constGen11_19, ProbComp.eval_pure, _root_.PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    decide
  have h1 := advantage_gameOn_bgIdealPadGame_le 0 constGen11_19 hsize4 (constFalseAdv 0) true
  have h2 := advantage_blumGoldwasser_le 0 constGen11_19 hsize4 (constFalseAdv 0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  refine ⟨h1.trans_eq (by norm_num), h2.trans_eq (by norm_num), by norm_num⟩

example : ∀ n : ℕ, ∃ d : BlumDesc,
    n ≤ d.p.size ∧ n ≤ d.q.size ∧
    Encryption.advantage
      (gameOn (validMessages 0) (keyGen fun _ => pure d) encrypt (constFalseAdv 0)) n ≤
      10 / 2 ^ n := by
  intro n
  obtain ⟨p, hpn, hp, hp3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 ^ n) (q := 4) (a := 3) (by decide) (by decide)
  obtain ⟨q, hqp, hq, hq3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (q := 4) (a := 3) (by decide) (by decide)
  have hp_mod : p % 4 = 3 := hp3
  have hq_mod : q % 4 = 3 := hq3
  let d : BlumDesc := ⟨p, q, hp, hq, hqp.ne, hp_mod, hq_mod⟩
  have hps : n ≤ d.p.size := (Nat.lt_size.mpr hpn.le).le
  have hqs : n ≤ d.q.size := (Nat.lt_size.mpr (show 2 ^ n ≤ q by omega)).le
  have hbound := advantage_blumGoldwasser_le 0 (fun _ => pure d) (n := n)
    (fun d' hd' => by
      simp only [ProbComp.eval_pure, _root_.PMF.support_pure, Set.mem_singleton_iff] at hd'
      subst hd'
      exact ⟨hps, hqs⟩)
    (constFalseAdv 0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, add_zero] at hbound
  exact ⟨d, hps, hqs, hbound⟩

example :
    bgIdealPadGame 0 constGen21 (constFalseAdv 0) 0 = _root_.PMF.pure false ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      (constFalseAdv 1) false 0) = _root_.PMF.pure false := by
  refine ⟨?_, ?_⟩
  · unfold bgIdealPadGame constGen21 constFalseAdv
    simp only [ProbComp.eval_pure, _root_.PMF.pure_bind,
      validMessages, List.length_replicate, and_self, decide_true, ↓reduceIte,
      _root_.PMF.bind_const]
  · rw [eval_gameOn_blumGoldwasser]
    simp only [constGen21, constFalseAdv, ProbComp.eval_pure, _root_.PMF.pure_bind,
      validMessages, List.length_replicate, and_self, decide_true, ↓reduceIte]
    refine (congrArg (_root_.PMF.bind _) (funext fun seed? => ?_)).trans
      (_root_.PMF.bind_const _ _)
    cases seed?
    · exact _root_.PMF.bind_const _ _
    · refine (congrArg (_root_.PMF.bind _) (funext fun mask? => ?_)).trans
        (_root_.PMF.bind_const _ _)
      cases mask? <;> rfl

/-! ### 2. Fixed-modulus breaks (`N = 21` and `N = 77`), `k = 0` sharpness, and refutation -/

example :
    WordAdversary.IsPPT (fixedModulusAdv d21 4) ∧
    (∀ n, 1 - 1 / 2 ^ (n + 2) ≤ Encryption.advantage (gameOn (validMessages 4) (keyGen constGen21)
      encrypt (fixedModulusAdv d21 4)) n) ∧
    ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen21) encrypt ∧
    Encryption.advantage (gameOn (validMessages 0) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 0)) 0 = 0 := by
  refine ⟨isPPT_fixedModulusAdv d21 4,
    fun n => advantage_gameOn_fixedModulusAdv (d := d21) (k := 4) (by decide) n,
    not_indcpaOn_blumGoldwasserGL_fixedLen_fixedModulus (d := d21) (k := 4) (by decide), ?_⟩
  rw [Encryption.advantage, eval_gameOn_blumGoldwasser, eval_gameOn_blumGoldwasser]
  simp only [fixedModulusAdv, ProbComp.eval_pure, _root_.PMF.pure_bind,
    List.replicate_zero, ite_self, Game.advantage_self]

example :
    99 / 100 < Encryption.advantage (gameOn (validMessages 2) (keyGen constGen77) encrypt
      (fixedModulusAdv d77 2)) 5 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A true m))
      queryWithin (fun _ _ => 99 / 100) := by
  have hgt : (99 / 100 : ℝ≥0) < Encryption.advantage
      (gameOn (validMessages 2) (keyGen constGen77) encrypt (fixedModulusAdv d77 2)) 5 := by
    unfold constGen77
    refine lt_of_lt_of_le ?_ (advantage_gameOn_fixedModulusAdv (d := d77) (k := 2) (by decide) 5)
    have h128 : (1 / 2 ^ (5 + 2) : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub h128]
    push_cast
    norm_num
  refine ⟨hgt, Game.IndistinguishableWithin.not_of_lt 5 0 (fixedModulusAdv d77 2)
    (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩) hgt⟩

/-! ### 3. Zero-advantage check for `partialStateOneAdv` (`N = 21`, `n = 0`) -/

example :
    WordAdversary.IsPPT partialStateOneAdv ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv false 0) = _root_.PMF.pure false ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv true 0) = _root_.PMF.pure false ∧
    Encryption.advantage (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv) 0 = 0 :=
  ⟨isPPT_partialStateOneAdv,
    eval_gameOn_partialStateOneAdv_false constGen21 0,
    eval_gameOn_partialStateOneAdv_true constGen21 0,
    advantage_gameOn_partialStateOneAdv constGen21 0⟩

/-! ### 4. Validation and seed-sampling regression tests -/

private def malleatedDelimit : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: malleatedDelimit w

/-- Decryption rejects zero/one/modulus/unreduced final states and empty/all-zero masks across
every `BlumDesc`. -/
example (d : BlumDesc) (mask ctBits : List Bool) (finalState k : ℕ) (hk : 1 ≤ k) :
    let sk := encProd encNat encNat (d.p, d.q)
    decrypt sk (encProd encBits (encProd encNat encBits) (mask, 0, ctBits)) = none ∧
    decrypt sk (encProd encBits (encProd encNat encBits) (mask, 1, ctBits)) = none ∧
    decrypt sk (encProd encBits (encProd encNat encBits) (mask, d.modulus, ctBits)) = none ∧
    decrypt sk (encProd encBits (encProd encNat encBits)
      (mask, finalState + k * d.modulus, ctBits)) = none ∧
    decrypt sk (encProd encBits (encProd encNat encBits) ([], finalState, ctBits)) = none ∧
    decrypt sk (encProd encBits (encProd encNat encBits)
      (List.replicate (encNat d.modulus).length false, finalState, ctBits)) = none := by
  intro sk
  have hof : ∀ n : ℕ, ofBits n.bits = n := Nat.foldr_bit_bits
  have hmul : d.modulus ≤ finalState + k * d.modulus := by
    have : d.modulus ≤ k * d.modulus := Nat.le_mul_of_pos_left _ hk
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [sk, encProd_apply, encNat_apply, encBits_apply, ofBits]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [sk, encProd_apply, encNat_apply, encBits_apply, hof, show ofBits [true] = 1 by decide]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [sk, encProd_apply, encNat_apply, encBits_apply, hof, BlumDesc.modulus]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp only [sk, encProd_apply, encNat_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, hof]
    intro h
    exact absurd h.2.2.2.2.2.2.2.2.1 (not_lt.mpr hmul)
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [sk, encProd_apply, encBits_apply]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [sk, encProd_apply, encBits_apply]

/-- Decryption rejects malleated ciphertext framing, empty ciphertexts, and malformed secret
keys. -/
example (sk mask ct : List Bool) (finalState : ℕ) :
    let ctM := delimit mask ++ malleatedDelimit (encNat finalState)
    decrypt sk ctM = none ∧
    decrypt sk [] = none ∧
    decrypt [] ct = none ∧
    decrypt [true] ct = none ∧
    decrypt [false] ct = none ∧
    decrypt (encProd encNat encNat (3, 3)) ct = none ∧
    decrypt (encProd encNat encNat (5, 7)) ct = none := by
  intro ctM
  have hof : ∀ n : ℕ, ofBits n.bits = n := Nat.foldr_bit_bits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [decrypt_eq_none_iff]
    dsimp only
    intro h
    have hct := h.2.1
    have hne : ∀ w : List Bool, malleatedDelimit w ≠ delimit w := fun w => by
      induction w with
      | nil => decide
      | cons b w ih =>
        intro heq
        simp only [malleatedDelimit, delimit_cons, List.cons.injEq, true_and] at heq
        exact ih heq
    have hund : ∀ w : List Bool, undelimit (malleatedDelimit w) = w := fun w => by
      induction w with
      | nil => rfl
      | cons b w ih => simp [malleatedDelimit, ih]
    have hdrop : ∀ w : List Bool, dropDelimited (malleatedDelimit w) = [] := fun w => by
      induction w with
      | nil => rfl
      | cons b w ih => simp [malleatedDelimit, ih]
    simp only [ctM, undelimit_delimit_append, dropDelimited_delimit_append, hund, hdrop,
      encNat_apply, hof, encProd_apply, encBits_apply, List.append_nil] at hct
    exact hne (encNat finalState) (List.append_cancel_left hct.symm)
  · exact decrypt_nil sk
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [ofBits]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [ofBits]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [ofBits]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [encProd_apply, encNat_apply, hof]
  · rw [decrypt_eq_none_iff]
    dsimp only
    simp [encProd_apply, encNat_apply, hof]

/-- Concrete `N = 21` and `N = 77` boundary tests: prime-factor non-units and non-QR units are
rejected, while genuine quadratic-residue stream ciphertexts round-trip cleanly. -/
example :
    let sk21 := encProd encNat encNat (3, 7)
    let mask21 : List Bool := [false, true, false, false, false]
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 0, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 1, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 3, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 7, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 14, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 20, [false])) = none ∧
    decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, 21, [false])) = none ∧
    (let res := bgStream 21 mask21 (powMod 21 2 2) [true, false, true]
     decrypt sk21 (encProd encBits (encProd encNat encBits) (mask21, res.1, res.2)) =
       some [true, false, true]) ∧
    (let sk77 := encProd encNat encNat (7, 11)
     let mask77 : List Bool := [true, false, true, false, false, false, true]
     decrypt sk77 (encProd encBits (encProd encNat encBits) (mask77, 7, [true])) = none ∧
     decrypt sk77 (encProd encBits (encProd encNat encBits) (mask77, 11, [true])) = none ∧
     decrypt sk77 (encProd encBits (encProd encNat encBits) (mask77, 76, [true])) = none ∧
     let res := bgStream 77 mask77 (powMod 77 3 2) [false, true, true]
     decrypt sk77 (encProd encBits (encProd encNat encBits) (mask77, res.1, res.2)) =
       some [false, true, true]) := by
  decide

/-- Validated `encrypt` excludes `finalState = 1` seed collapse and all-zero masks across every
`BlumDesc`. -/
example (d : BlumDesc) (n : ℕ) (m mask cs : List Bool) (fs : ℕ) :
    encProd encBits (encProd encNat encBits) (mask, 1, m.map (· ^^ mask.headD false)) ∉
      (ProbComp.eval (encrypt n (encNat d.modulus) m)).support ∧
    encProd encBits (encProd encNat encBits)
      (List.replicate (encNat d.modulus).length false, fs, cs) ∉
      (ProbComp.eval (encrypt n (encNat d.modulus) m)).support := by
  have hne_enc : ∀ (a : List Bool) (b : ℕ) (c : List Bool),
      encProd encBits (encProd encNat encBits) (a, b, c) ≠ [] := fun a b c h => by
    have hlen := congrArg List.length h
    rw [length_encProd] at hlen
    simp at hlen
  refine ⟨?_, ?_⟩
  · intro hct
    obtain ⟨r, mask', _, _, hsq, _, _, heq⟩ :=
      exists_of_mem_support_encrypt hct (hne_enc _ _ _)
    have hinj := (encProd encBits (encProd encNat encBits)).injective heq
    have hfs1 : (bgStream d.modulus mask' (powMod d.modulus r 2) m).1 = 1 :=
      (congrArg (fun x => x.2.1) hinj).symm
    exact bgStream_fst_ne_one ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩ mask' hsq m hfs1
  · intro hct
    obtain ⟨_, mask', _, _, _, _, hmnz, heq⟩ :=
      exists_of_mem_support_encrypt hct (hne_enc _ _ _)
    have hmeq : List.replicate (encNat d.modulus).length false = mask' :=
      congrArg Prod.fst ((encProd encBits (encProd encNat encBits)).injective heq)
    rw [← hmeq] at hmnz
    simp at hmnz

/-- Validated `encrypt` fails closed (`pure []`) on malformed or non-canonical public keys and does
not alias `encNat d.modulus` with trailing-zero extensions. -/
example (d : BlumDesc) (n : ℕ) (m : List Bool) :
    encrypt n (encNat 0) m = pure [] ∧
    encrypt n (encNat 1) m = pure [] ∧
    encrypt n (encNat 20) m = pure [] ∧
    encrypt n (encNat 22) m = pure [] ∧
    encrypt n [false] m = pure [] ∧
    encrypt n [false, false] m = pure [] ∧
    encrypt n (encNat d.modulus ++ [false]) m = pure [] ∧
    encrypt n (encNat d.modulus ++ [false]) m ≠ encrypt n (encNat d.modulus) m := by
  have hnil : encrypt n (encNat d.modulus ++ [false]) m = pure [] := by
    refine encrypt_eq_pure_nil_of_not_isValidBlumPublicKey ?_ m
    have hbit : ofBits (encNat d.modulus ++ [false]) = d.modulus := by
      have hof : ofBits (encNat d.modulus) = d.modulus := Nat.foldr_bit_bits d.modulus
      rw [← hof]
      simp [ofBits, Nat.bit]
    have hne : encNat d.modulus ≠ encNat d.modulus ++ [false] := fun h => by
      have := congrArg List.length h
      simp at this
    dsimp only [isValidBlumPublicKey]
    rw [hbit, beq_false_of_ne hne]
    rfl
  refine ⟨encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m,
    encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m,
    encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m,
    encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m,
    encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m,
    encrypt_eq_pure_nil_of_not_isValidBlumPublicKey (by decide) m, hnil, ?_⟩
  intro heq
  rw [hnil] at heq
  have hab := encrypt_abort_prob_le d n m
  rw [← heq] at hab
  have h1 : Game.succProbability ((ProbComp.eval (pure ([] : List Bool))).map (· == [])) = 1 := by
    simp [Game.succProbability]
  rw [h1] at hab
  have hlt : (1 / 2 ^ (n + 2) : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
    rw [div_lt_one (by positivity)]
    linarith
  exact not_le_of_gt hlt hab

/-- Concrete `isValidSeed` boundary checks on `N = 21` and `N = 77`: zero, trivial square roots of
unity (`1`, `N - 1`, nontrivial roots of `1`), non-units, and out-of-range values are rejected,
while genuine non-degenerate units are accepted. -/
example :
    isValidSeed 21 0 = false ∧
    isValidSeed 21 1 = false ∧
    isValidSeed 21 2 = true ∧
    isValidSeed 21 3 = false ∧
    isValidSeed 21 7 = false ∧
    isValidSeed 21 8 = false ∧
    isValidSeed 21 13 = false ∧
    isValidSeed 21 20 = false ∧
    isValidSeed 21 21 = false ∧
    isValidSeed 77 1 = false ∧
    isValidSeed 77 3 = true ∧
    isValidSeed 77 34 = false ∧
    isValidSeed 77 43 = false ∧
    isValidSeed 77 76 = false := by
  decide

end CslibFrontierTests.Crypto.ConcreteBlumGoldwasser
