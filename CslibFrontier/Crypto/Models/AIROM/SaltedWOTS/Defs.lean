/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.Nat.Radix.Digit

/-!
# Salted Random-Oracle Winternitz Hash-Chain One-Time Signature Definitions

Defines step-indexed domain-separated Winternitz hash chains `wotsChain` using random oracle
`H : Salt x Fin L x Fin w x X -> X` (calling `H (a, i, step, x)` at chain `i` and step `step`),
key generation (`wotsPk`), signing (`wotsSign`), verification (`wotsVerify`), completeness
(`wotsVerify_sign`), the concrete base-`w` Winternitz checksum digit encoding (`wotsEnc`,
`wotsEnc_incomparable`), oracle-program evaluators (`wotsChainM`, `wotsEvalVecM`, `wotsPkM`,
`wotsSignM`, `wotsVerifyM`), and the adaptive 1-signing-query EUF-1-CMA experiments and `AI-ROM`
games (`wots1CmaExp`, `wots1SignCmaExp`, `wots1CmaGame`, `wots1SignCmaGame`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedWOTS.wotsChain`, `Cslib.Crypto.AIROM.SaltedWOTS.wotsPk`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wotsSign`, `Cslib.Crypto.AIROM.SaltedWOTS.wotsVerify`: pure
  salted step-indexed Winternitz hash-chain operations.
* `Cslib.Crypto.AIROM.SaltedWOTS.wotsChecksum`, `Cslib.Crypto.AIROM.SaltedWOTS.wotsEnc`:
  concrete base-`w` Winternitz checksum digit encoding built on `Cslib.Radix.digit`.
* `Cslib.Crypto.AIROM.SaltedWOTS.wotsChainM`, `Cslib.Crypto.AIROM.SaltedWOTS.wotsEvalVecM`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wotsPkM`, `Cslib.Crypto.AIROM.SaltedWOTS.wotsSignM`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wotsVerifyM`: oracle-program evaluators matching the pure maps.
* `Cslib.Crypto.AIROM.SaltedWOTS.WotsChallenge`, `Cslib.Crypto.AIROM.SaltedWOTS.WotsQuery`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wots1CmaExpAux`, `Cslib.Crypto.AIROM.SaltedWOTS.wots1CmaExp`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wots1SignCmaExp`, `Cslib.Crypto.AIROM.SaltedWOTS.wots1CmaGame`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wots1SignCmaGame`: adaptive 1-signing-query EUF-1-CMA
  experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedWOTS.wotsChain_add`: chain composition law.
* `Cslib.Crypto.AIROM.SaltedWOTS.wotsVerify_sign`: exact signing-verification completeness.
* `Cslib.Crypto.AIROM.SaltedWOTS.wotsEnc_incomparable`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wotsEnc_injective`,
  `Cslib.Crypto.AIROM.SaltedWOTS.exists_lt_pred_of_incomparable`,
  `Cslib.Crypto.AIROM.SaltedWOTS.wotsMsg_nontrivial`: incomparability, injectivity, and
  nontriviality of the Winternitz checksum encoding.
* `Cslib.Crypto.AIROM.SaltedWOTS.isQueryBounded_wots1CmaExpAux`: experiment query bound
  `2 * T + 3 * L * (w - 1)`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Hash Chain and WOTS Scheme -/

/-- The random-oracle domain for salted step-indexed Winternitz hash chains:
`(salt, chainIndex, stepIndex, digest)`. -/
public abbrev WotsDom (Salt X : Type) (L w : ℕ) : Type :=
  Salt × Fin L × Fin w × X

/-- Evaluate `steps` steps of the domain-separated hash chain `i` starting at step index `start`
and input digest `x` under salt `a` and oracle `H`. Steps with `start + step >= w` do nothing. -/
@[expose] public def wotsChain {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (i : Fin L) (start : ℕ) : ℕ → X → X
  | 0, x => x
  | steps + 1, x =>
    if h : start + steps < w then
      H (a, i, ⟨start + steps, h⟩, wotsChain H a i start steps x)
    else
      wotsChain H a i start steps x

/-- Zero chain steps return the input digest unchanged. -/
@[simp] public theorem wotsChain_zero {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (i : Fin L) (start : ℕ) (x : X) :
    wotsChain H a i start 0 x = x := rfl

/-- Composition law for step-indexed Winternitz hash chains. -/
public theorem wotsChain_add {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (i : Fin L) (start s₁ s₂ : ℕ) (x : X) :
    wotsChain H a i (start + s₁) s₂ (wotsChain H a i start s₁ x) =
      wotsChain H a i start (s₁ + s₂) x := by
  induction s₂ with
  | zero => rfl
  | succ s₂ ih =>
    have heq : start + s₁ + s₂ = start + (s₁ + s₂) := by omega
    rw [wotsChain, Nat.add_succ, wotsChain, ih]
    by_cases h : start + (s₁ + s₂) < w
    · have h' : start + s₁ + s₂ < w := heq ▸ h
      rw [dite_eq_left h', dite_eq_left h]
      exact congrArg (fun idx => H (a, i, idx, wotsChain H a i start (s₁ + s₂) x)) (Fin.ext heq)
    · have h' : ¬ (start + s₁ + s₂ < w) := heq ▸ h
      rw [dite_eq_right h', dite_eq_right h]

/-- WOTS chain outputs depend only on oracle values at indices `start <= step < start + steps`. -/
public theorem wotsChain_congr {Salt X : Type} {L w : ℕ}
    {H₁ H₂ : WotsDom Salt X L w → X} {a : Salt} {i : Fin L} {start steps : ℕ} {x : X}
    (h : ∀ r : Fin w, start ≤ r.val → r.val < start + steps → ∀ v : X,
      H₁ (a, i, r, v) = H₂ (a, i, r, v)) :
    wotsChain H₁ a i start steps x = wotsChain H₂ a i start steps x := by
  induction steps with
  | zero => rfl
  | succ s ih =>
    have ih' := ih fun r h1 h2 v => h r h1 (by omega) v
    simp only [wotsChain, ih']
    split_ifs with hlt
    · exact h ⟨start + s, hlt⟩ (Nat.le_add_right start s)
        (Nat.add_lt_add_left (Nat.lt_succ_self s) start) _
    · rfl

/-- Salted WOTS public key: `pk i = chain 0 (w - 1) (sk i)`. -/
@[expose] public def wotsPk {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (sk : Fin L → X) : Fin L → X :=
  fun i => wotsChain H a i 0 (w - 1) (sk i)

/-- Salted WOTS signature on message `m` under encoding `enc`:
`sig i = chain 0 (enc m i) (sk i)`. -/
@[expose] public def wotsSign {Salt X Msg : Type} {L w : ℕ}
    (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (sk : Fin L → X) (m : Msg) : Fin L → X :=
  fun i => wotsChain H a i 0 (enc m i).val (sk i)

/-- Salted WOTS verification: checks `chain (enc m i) (w - 1 - enc m i) (sig i) = pk i` for every
coordinate `i : Fin L`. -/
@[expose] public def wotsVerify {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (pk : Fin L → X) (m : Msg) (sig : Fin L → X) : Bool :=
  decide (∀ i : Fin L, wotsChain H a i (enc m i).val (w - 1 - (enc m i).val) (sig i) = pk i)

/-- Exact completeness of salted WOTS signing and verification for all `L, w : Nat`. -/
@[simp] public theorem wotsVerify_sign {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (sk : Fin L → X) (m : Msg) :
    wotsVerify enc H a (wotsPk H a sk) m (wotsSign enc H a sk m) = true := by
  simp only [wotsVerify, wotsPk, wotsSign]
  refine decide_eq_true fun i => ?_
  have hadd := wotsChain_add H a i 0 (enc m i).val (w - 1 - (enc m i).val) (sk i)
  have hsum : (enc m i).val + (w - 1 - (enc m i).val) = w - 1 := by
    have := (enc m i).isLt
    omega
  simpa [hsum] using hadd

/-! ### Concrete Winternitz Checksum Digit Encoding -/

/-- Winternitz checksum of an `l1`-digit base-`w` message: `sum j, (w - 1 - m j)`. -/
@[expose] public def wotsChecksum {l₁ w : ℕ} (m : Fin l₁ → Fin w) : ℕ :=
  ∑ j : Fin l₁, (w - 1 - (m j).val)

/-- The Winternitz checksum is at most `l1 * (w - 1)`. -/
public theorem wotsChecksum_le {l₁ w : ℕ} (m : Fin l₁ → Fin w) :
    wotsChecksum m ≤ l₁ * (w - 1) := by
  calc wotsChecksum m ≤ ∑ _j : Fin l₁, (w - 1) :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = l₁ * (w - 1) := by simp

/-- Concrete Winternitz checksummed digit encoding mapping `Fin l1 -> Fin w` to
`Fin (l1 + l2) -> Fin w` whenever `l1 * (w - 1) < w ^ l2`. -/
@[expose] public def wotsEnc {l₁ l₂ w : ℕ} (hl : l₁ * (w - 1) < w ^ l₂)
    (m : Fin l₁ → Fin w) : Fin (l₁ + l₂) → Fin w :=
  fun i =>
    if h : i.val < l₁ then m ⟨i.val, h⟩
    else
      have hw : 0 < w := by
        by_contra h0
        have hw0 : w = 0 := by omega
        have hl2 : 0 < l₂ := by omega
        subst hw0
        rw [Nat.zero_pow hl2] at hl
        exact Nat.not_lt_zero _ hl
      ⟨Cslib.Radix.digit w (wotsChecksum m) (i.val - l₁), Cslib.Radix.digit_lt hw _ _⟩

/-- **Winternitz Incomparability.** For any distinct messages `m1 != m2`, there is a coordinate
`i : Fin (l1 + l2)` where `wotsEnc hl m1 i < wotsEnc hl m2 i`. -/
public theorem wotsEnc_incomparable {l₁ l₂ w : ℕ} (hl : l₁ * (w - 1) < w ^ l₂)
    {m₁ m₂ : Fin l₁ → Fin w} (hne : m₁ ≠ m₂) :
    ∃ i : Fin (l₁ + l₂), wotsEnc hl m₁ i < wotsEnc hl m₂ i := by
  by_contra hall
  push Not at hall
  have hmsg_le : ∀ j : Fin l₁, (m₂ j).val ≤ (m₁ j).val := fun j => by
    have h := hall ⟨j.val, by omega⟩
    rw [wotsEnc, wotsEnc, dite_eq_left j.isLt, dite_eq_left j.isLt] at h
    exact h
  have hne_val : ∃ j₀ : Fin l₁, m₂ j₀ ≠ m₁ j₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun j => (h j).symm)
  obtain ⟨j₀, hj₀⟩ := hne_val
  have hj₀_lt : (m₂ j₀).val < (m₁ j₀).val :=
    lt_of_le_of_ne (hmsg_le j₀) (fun heq => hj₀ (Fin.ext heq))
  have hck_lt : wotsChecksum m₁ < wotsChecksum m₂ :=
    Finset.sum_lt_sum (fun j _ => Nat.sub_le_sub_left (hmsg_le j) (w - 1))
      ⟨j₀, Finset.mem_univ j₀, by
        have := (m₁ j₀).isLt
        omega⟩
  have hdig_le : ∀ k < l₂,
      Cslib.Radix.digit w (wotsChecksum m₂) k ≤ Cslib.Radix.digit w (wotsChecksum m₁) k :=
    fun k hk => by
      have h := hall ⟨l₁ + k, by omega⟩
      have hnot : ¬ (l₁ + k < l₁) := by omega
      rw [wotsEnc, wotsEnc, dite_eq_right hnot, dite_eq_right hnot] at h
      simpa [Fin.le_def, Nat.add_sub_cancel_left] using h
  have hsum_le : wotsChecksum m₂ ≤ wotsChecksum m₁ := by
    calc wotsChecksum m₂
        = wotsChecksum m₂ % w ^ l₂ :=
          (Nat.mod_eq_of_lt (lt_of_le_of_lt (wotsChecksum_le m₂) hl)).symm
      _ = ∑ k ∈ Finset.range l₂, w ^ k * Cslib.Radix.digit w (wotsChecksum m₂) k :=
          (Cslib.Radix.sum_digit_mul_pow w _ l₂).symm
      _ ≤ ∑ k ∈ Finset.range l₂, w ^ k * Cslib.Radix.digit w (wotsChecksum m₁) k :=
          Finset.sum_le_sum fun k hk =>
            Nat.mul_le_mul_left _ (hdig_le k (Finset.mem_range.mp hk))
      _ = wotsChecksum m₁ % w ^ l₂ := Cslib.Radix.sum_digit_mul_pow w _ l₂
      _ = wotsChecksum m₁ := Nat.mod_eq_of_lt (lt_of_le_of_lt (wotsChecksum_le m₁) hl)
  omega

/-- Every incomparable encoding is injective. -/
public theorem wotsEnc_injective {Msg : Type} {L w : ℕ} {enc : Msg → Fin L → Fin w}
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i) :
    Function.Injective enc := fun m₁ m₂ h => by
  by_contra hne
  obtain ⟨i, hi⟩ := hinc m₁ m₂ hne
  exact lt_irrefl _ (h ▸ hi)

/-- Any incomparable encoding on a nontrivial message space ensures every message has at least one
coordinate strictly below `w - 1`. -/
public theorem exists_lt_pred_of_incomparable {Msg : Type} [Nontrivial Msg] {L w : ℕ}
    {enc : Msg → Fin L → Fin w}
    (hinc : ∀ m₁ m₂ : Msg, m₁ ≠ m₂ → ∃ i : Fin L, enc m₁ i < enc m₂ i) (m : Msg) :
    ∃ i : Fin L, (enc m i).val + 1 < w := by
  obtain ⟨m', hm'⟩ := exists_ne m
  obtain ⟨i, hi⟩ := hinc m m' hm'.symm
  have hlt := (enc m' i).isLt
  exact ⟨i, by omega⟩

/-- The message space `Fin l1 -> Fin w` is nontrivial whenever `1 <= l1` and `2 <= w`. -/
public theorem wotsMsg_nontrivial {l₁ w : ℕ} (hl₁ : 1 ≤ l₁) (hw : 2 ≤ w) :
    Nontrivial (Fin l₁ → Fin w) :=
  ⟨⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, fun h => by
    have := congrArg (fun f => (f ⟨0, by omega⟩).val) h
    simp at this⟩⟩

/-! ### Oracle-Program Evaluators -/

/-- Oracle-program evaluator for `wotsChain`. -/
@[expose] public noncomputable def wotsChainM {Salt X : Type} {L w : ℕ}
    (a : Salt) (i : Fin L) (start : ℕ) : ℕ → X →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) X
  | 0, x => pure x
  | steps + 1, x => do
    let y ← wotsChainM a i start steps x
    if h : start + steps < w then
      ProbOracleComp.query (a, i, ⟨start + steps, h⟩, y)
    else
      pure y

/-- Running `wotsChainM` against a fixed oracle `H` deterministically returns `wotsChain`. -/
@[simp] public theorem run_wotsChainM {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (i : Fin L) (start steps : ℕ) (x : X) :
    (wotsChainM a i start steps x).run (fun q => pure (H q)) =
      pure (wotsChain H a i start steps x) := by
  induction steps with
  | zero => rfl
  | succ s ih =>
    simp only [wotsChainM, wotsChain, run_bind, ih, pure_bind]
    split_ifs
    · simp
    · simp

/-- `wotsChainM` makes at most `steps` oracle queries. -/
public theorem isQueryBounded_wotsChainM {Salt X : Type} {L : ℕ} (w : ℕ)
    (a : Salt) (i : Fin L) (start steps : ℕ) (x : X) :
    (wotsChainM (w := w) a i start steps x).IsQueryBounded steps := by
  induction steps with
  | zero => exact .pure _ 0
  | succ s ih =>
    unfold wotsChainM
    refine ih.bind fun y => ?_
    split_ifs with h
    · exact IsQueryBounded.query (spec := fun _ : WotsDom Salt X L w => X) (a, i, ⟨start + s, h⟩, y)
    · exact .pure y 1

/-- Evaluate `wotsChainM` over the first `n` coordinates of `Fin L`, updating `inputFn` in place
without `Fin.cons`. -/
@[expose] public noncomputable def wotsEvalVecM {Salt X : Type} {L w : ℕ} (a : Salt)
    (startFn stepsFn : Fin L → ℕ) (inputFn : Fin L → X) :
    ℕ → ProbOracleComp (fun _ : WotsDom Salt X L w => X) (Fin L → X)
  | 0 => pure inputFn
  | n + 1 => do
    let acc ← wotsEvalVecM a startFn stepsFn inputFn n
    if h : n < L then
      let i : Fin L := ⟨n, h⟩
      let y ← wotsChainM a i (startFn i) (stepsFn i) (inputFn i)
      return Function.update acc i y
    else
      return acc

/-- Running `wotsEvalVecM` against `H` updates every coordinate `j.val < n` to its chain output. -/
public theorem run_wotsEvalVecM {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt)
    (startFn stepsFn : Fin L → ℕ) (inputFn : Fin L → X) (n : ℕ) :
    (wotsEvalVecM a startFn stepsFn inputFn n).run (fun q => pure (H q)) =
      pure (fun j : Fin L =>
        if j.val < n then wotsChain H a j (startFn j) (stepsFn j) (inputFn j) else inputFn j) := by
  induction n with
  | zero => simp [wotsEvalVecM]
  | succ n ih =>
    simp only [wotsEvalVecM, run_bind, ih, pure_bind]
    split_ifs with h
    · simp only [run_bind, run_wotsChainM, pure_bind, run_pure]
      congr 1
      funext j
      by_cases hjn : j.val = n
      · have heq : j = ⟨n, h⟩ := Fin.ext hjn
        simp [heq]
      · have hne : j ≠ ⟨n, h⟩ := fun heq => hjn (congrArg Fin.val heq)
        have hiff : j.val < n + 1 ↔ j.val < n := by omega
        simp [hne, hiff]
    · simp only [run_pure]
      congr 1
      funext j
      have hiff : j.val < n + 1 ↔ j.val < n := by omega
      simp [hiff]

/-- `wotsEvalVecM ... n` makes at most `n * (w - 1)` queries when every chain runs at most `w - 1`
steps. -/
public theorem isQueryBounded_wotsEvalVecM {Salt X : Type} {L : ℕ} (w : ℕ) (a : Salt)
    (startFn stepsFn : Fin L → ℕ) (inputFn : Fin L → X)
    (hsteps : ∀ i : Fin L, stepsFn i ≤ w - 1) (n : ℕ) :
    (wotsEvalVecM (w := w) a startFn stepsFn inputFn n).IsQueryBounded (n * (w - 1)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact .pure _ 0
  | succ n ih =>
    unfold wotsEvalVecM
    have hmul : n * (w - 1) + (w - 1) = (n + 1) * (w - 1) := by ring
    refine (ih.bind fun acc => ?_).mono hmul.le
    split_ifs with h
    · exact ((isQueryBounded_wotsChainM w a ⟨n, h⟩ _ _ _).mono (hsteps ⟨n, h⟩)).bind fun _ =>
        .pure _ 0
    · exact .pure acc (w - 1)

/-- Oracle-program computation of `wotsPk`. -/
@[expose] public noncomputable def wotsPkM {Salt X : Type} {L w : ℕ}
    (a : Salt) (sk : Fin L → X) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) (Fin L → X) :=
  wotsEvalVecM a (fun _ => 0) (fun _ => w - 1) sk L

/-- Oracle-program computation of `wotsSign`. -/
@[expose] public noncomputable def wotsSignM {Salt X Msg : Type} {L w : ℕ}
    (enc : Msg → Fin L → Fin w) (a : Salt) (sk : Fin L → X) (m : Msg) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) (Fin L → X) :=
  wotsEvalVecM a (fun _ => 0) (fun i => (enc m i).val) sk L

/-- Oracle-program computation of `wotsVerify`. -/
@[expose] public noncomputable def wotsVerifyM {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (a : Salt) (pk : Fin L → X) (m : Msg) (sig : Fin L → X) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) Bool := do
  let res ← wotsEvalVecM a (fun i => (enc m i).val) (fun i => w - 1 - (enc m i).val) sig L
  return decide (res = pk)

/-- Running `wotsPkM` against `H` deterministically returns `wotsPk`. -/
@[simp] public theorem run_wotsPkM {Salt X : Type} {L w : ℕ}
    (H : WotsDom Salt X L w → X) (a : Salt) (sk : Fin L → X) :
    (wotsPkM a sk).run (fun q => pure (H q)) = pure (wotsPk H a sk) := by
  rw [wotsPkM, run_wotsEvalVecM]
  congr 1
  funext j
  simp [wotsPk, j.isLt]

/-- Running `wotsSignM` against `H` deterministically returns `wotsSign`. -/
@[simp] public theorem run_wotsSignM {Salt X Msg : Type} {L w : ℕ}
    (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (sk : Fin L → X) (m : Msg) :
    (wotsSignM enc a sk m).run (fun q => pure (H q)) = pure (wotsSign enc H a sk m) := by
  rw [wotsSignM, run_wotsEvalVecM]
  congr 1
  funext j
  simp [wotsSign, j.isLt]

/-- Running `wotsVerifyM` against `H` deterministically returns `wotsVerify`. -/
@[simp] public theorem run_wotsVerifyM {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H : WotsDom Salt X L w → X)
    (a : Salt) (pk : Fin L → X) (m : Msg) (sig : Fin L → X) :
    (wotsVerifyM enc a pk m sig).run (fun q => pure (H q)) =
      pure (wotsVerify enc H a pk m sig) := by
  rw [wotsVerifyM, run_bind, run_wotsEvalVecM, pure_bind, run_pure]
  congr 1
  simp only [wotsVerify, decide_eq_decide]
  refine ⟨fun h i => ?_, fun h => funext fun i => ?_⟩
  · simpa [i.isLt] using congrFun h i
  · simpa [i.isLt] using h i

/-- `wotsPkM` makes at most `L * (w - 1)` oracle queries. -/
public theorem isQueryBounded_wotsPkM {Salt X : Type} {L : ℕ} (w : ℕ)
    (a : Salt) (sk : Fin L → X) :
    (wotsPkM (w := w) a sk).IsQueryBounded (L * (w - 1)) :=
  isQueryBounded_wotsEvalVecM w a _ _ _ (fun _ => le_rfl) L

/-- `wotsSignM` makes at most `L * (w - 1)` oracle queries. -/
public theorem isQueryBounded_wotsSignM {Salt X Msg : Type} {L w : ℕ}
    (enc : Msg → Fin L → Fin w) (a : Salt) (sk : Fin L → X) (m : Msg) :
    (wotsSignM enc a sk m).IsQueryBounded (L * (w - 1)) :=
  isQueryBounded_wotsEvalVecM w a _ _ _ (fun i => by
    have hlt := (enc m i).isLt
    omega) L

/-- `wotsVerifyM` makes at most `L * (w - 1)` oracle queries. -/
public theorem isQueryBounded_wotsVerifyM {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (a : Salt) (pk : Fin L → X) (m : Msg) (sig : Fin L → X) :
    (wotsVerifyM enc a pk m sig).IsQueryBounded (L * (w - 1)) :=
  (isQueryBounded_wotsEvalVecM w a _ _ _ (fun _ => Nat.sub_le _ _) L).bind fun _ => .pure _ 0

/-! ### Adaptive EUF-1-CMA Experiments and `AI-ROM` Games -/

/-- Per-round input delivered to an adaptive EUF-1-CMA salted WOTS adversary: public salt `salt`,
public key `pk`, and optional `(state, signature)` reply from a prior signing query. -/
public structure WotsChallenge (Salt X State : Type) (L : ℕ) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public key vector `pk i = chain 0 (w - 1) (sk i)`. -/
  pk : Fin L → X
  /-- Optional state and signature returned by the single allowed signing query. -/
  reply : Option (State × (Fin L → X))

/-- Adaptive EUF-1-CMA adversary action: request a signature on `msg` or submit a forgery. -/
public inductive WotsQuery (Msg X State : Type) (L : ℕ) where
  /-- Request a signature on `msg`, passing `nextState` to the second round. -/
  | sign (msg : Msg) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : Msg) (sig : Fin L → X)

/-- Adaptive 1-signing-query EUF-1-CMA experiment for salted WOTS. When `requireSign = false`,
the adversary may forge with `0` or `1` signing query; when `requireSign = true`, it must submit
one signing query `m0` and forge on a distinct message `m != m0`. -/
@[expose] public noncomputable def wots1CmaExpAux {Salt X Msg State : Type} {L w : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ (Fin L → X))
  let pk ← wotsPkM a sk
  match ← B ⟨a, pk, none⟩ with
  | .forge m sig =>
    if requireSign then return false
    else wotsVerifyM enc a pk m sig
  | .sign m₀ st' =>
    let sig₀ ← wotsSignM enc a sk m₀
    match ← B ⟨a, pk, some (st', sig₀)⟩ with
    | .sign _ _ => return false
    | .forge m sig =>
      let ok ← wotsVerifyM enc a pk m sig
      return decide (m ≠ m₀) && ok

/-- Adaptive EUF-1-CMA experiment allowing `0` or `1` signing query. -/
@[expose] public noncomputable def wots1CmaExp {Salt X Msg State : Type} {L w : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (enc : Msg → Fin L → Fin w)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) Bool :=
  wots1CmaExpAux false enc B

/-- Adaptive EUF-1-CMA experiment requiring `1` signing query before forging on `m != m0`. -/
@[expose] public noncomputable def wots1SignCmaExp {Salt X Msg State : Type} {L w : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (enc : Msg → Fin L → Fin w)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    ProbOracleComp (fun _ : WotsDom Salt X L w => X) Bool :=
  wots1CmaExpAux true enc B

/-- The `AI-ROM` EUF-1-CMA game (allowing `0` or `1` signing query) for salted WOTS. -/
@[expose] public noncomputable def wots1CmaGame {Salt X Msg State : Type} {L w S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (enc : Msg → Fin L → Fin w)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L)) : Game :=
  airomGame (wots1CmaExp enc) A

/-- The `AI-ROM` EUF-1-CMA game (requiring `1` signing query) for salted WOTS. -/
@[expose] public noncomputable def wots1SignCmaGame {Salt X Msg State : Type} {L w S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (enc : Msg → Fin L → Fin w)
    (A : AIROMAdversary (WotsDom Salt X L w) X S (WotsChallenge Salt X State L)
      (WotsQuery Msg X State L)) : Game :=
  airomGame (wots1SignCmaExp enc) A

/-- `wots1CmaExpAux` lifts a per-round `T`-query adversary to a `(2 * T + 3 * L * (w - 1))`-query
Boolean oracle program. -/
public theorem isQueryBounded_wots1CmaExpAux {Salt X Msg State : Type} {L w T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Msg]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    {B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (wots1CmaExpAux requireSign enc B).IsQueryBounded (2 * T + 3 * L * (w - 1)) := by
  unfold wots1CmaExpAux
  have h1 : 0 + (0 + (L * (w - 1) + (T + (L * (w - 1) + (T + L * (w - 1)))))) =
      2 * T + 3 * L * (w - 1) := by ring
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin L → X))).bind fun sk =>
      (isQueryBounded_wotsPkM w a sk).bind fun pk =>
        (hB ⟨a, pk, none⟩).bind (m := L * (w - 1) + (T + L * (w - 1))) fun resp => ?_).mono h1.le
  cases resp with
  | forge m sig =>
    cases requireSign
    · exact (isQueryBounded_wotsVerifyM enc a pk m sig).mono (by omega)
    · exact .pure false _
  | sign m₀ st' =>
    refine (isQueryBounded_wotsSignM enc a sk m₀).bind fun sig₀ =>
      (hB ⟨a, pk, some (st', sig₀)⟩).bind (m := L * (w - 1)) fun resp₂ => ?_
    cases resp₂ with
    | sign _ _ => exact .pure false _
    | forge m sig =>
      exact (isQueryBounded_wotsVerifyM enc a pk m sig).bind fun _ => .pure _ 0

end Cslib.Crypto.AIROM.SaltedWOTS
