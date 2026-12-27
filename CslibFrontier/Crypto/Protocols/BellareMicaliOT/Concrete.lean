/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BellareMicaliOT
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete receiver-privacy bounds and degeneracy refutations for DH OT

This module packages the information-theoretic receiver-privacy characterizations of
`CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean` as `0`-error concrete
`Game.IndistinguishableWithin` theorems over arbitrary resource predicates `Within`, together with
explicit algebraic distinguishers achieving exact advantage `1` when the sender's parameter fails
to lie in `⟨g⟩` (including `g = 0` without assuming prime modulus `q`):

1. **Bellare–Micali OT (`bmReceiverGame`):** Exact `0`-error concrete receiver choice-bit privacy
   whenever `u` is a scalar multiple of `g` (`bmReceiver_indistinguishableWithin`), paired with
   `bmNotSmulDistinguisher` achieving exact `1` advantage
   (`bmReceiver_advantage_eq_one_of_not_smul`) for use with
   `Game.IndistinguishableWithin.not_of_lt`.
2. **Chou–Orlandi OT (`coReceiverGame`):** Exact `0`-error concrete receiver choice-bit privacy
   whenever `A = a • g` (`coReceiver_indistinguishableWithin`), paired with:
   - `coNotSmulDistinguisher` (`coReceiver_advantage_eq_one_of_not_smul`) in prime order when
     `c ≠ c'` and `¬ ∃ t, A = t • g`;
   - `coZeroGenDistinguisher` (`coReceiver_advantage_eq_one_zeroGen`) over any `[NeZero q]`
     (including composite `q`) when `g = 0` and `A ≠ 0`.

## Main definitions

* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiverGame`: receiver's message experiment in
  Bellare–Micali OT.
* `Cslib.Crypto.Protocols.BellareMicaliOT.bmNotSmulDistinguisher`: non-member distinguisher for
  Bellare–Micali OT.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiverGame`: receiver's message experiment in
  Chou–Orlandi OT.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coNotSmulDistinguisher`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coZeroGenDistinguisher`: explicit non-member and
  degenerate-generator distinguishers for Chou–Orlandi OT.

## Main results

* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiver_indistinguishableWithin`: `0`-error concrete
  receiver privacy in Bellare–Micali OT when `u = c • g`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.bmReceiver_advantage_eq_one_of_not_smul`: exact
  advantage-`1` break when `u ∉ ⟨g⟩`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_indistinguishableWithin`: `0`-error concrete
  receiver privacy in Chou–Orlandi OT when `A = a • g`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_advantage_eq_one_of_not_smul`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiver_advantage_eq_one_zeroGen`: exact advantage-`1`
  breaks when `A ∉ ⟨g⟩` or `g = 0, A ≠ 0` (yielding `{Within}` refutations via
  `Game.IndistinguishableWithin.not_of_lt`).

## References

* M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and Applications", CRYPTO 1989.
* T. Chou and C. Orlandi, "The Simplest Protocol for Oblivious Transfer", LATINCRYPT 2015.
-/

public section

namespace Cslib.Crypto.Protocols.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped NNReal

/-! ### Bellare–Micali receiver privacy -/

section BellareMicali

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- The Bellare–Micali receiver message experiment with choice bit `σ` against sender message `u`.
-/
@[expose] noncomputable def bmReceiverGame (g u : G) (σ : Bool)
    (adversary : ℕ → G × G → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup ((PMF.uniformOfFintype (ZMod q)).map fun b => ddhOTReceiverMsg g σ b u)
    (adversary n)

/-- **Concrete receiver privacy for Bellare–Micali OT:** whenever `u = c • g`, both receiver
message games have identical distribution and achieve `0` concrete distinguishing advantage over
every resource predicate `Within`. -/
theorem bmReceiver_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → G × G → ProbComp Bool) → Prop}
    {g u : G} (hu : ∃ c : ZMod q, u = c • g) :
    Game.IndistinguishableWithin (bmReceiverGame (q := q) g u false)
      (bmReceiverGame (q := q) g u true) Within fun _ _ => 0 := by
  intro n r adversary _
  simp only [bmReceiverGame, (map_ddhOTReceiverMsg_eq_iff g u).mpr hu, Game.advantage_self,
    le_refl]

open scoped Classical in
/-- Algebraic `⟨g⟩`-membership distinguisher for Bellare–Micali OT (`decide (∃ b, msg.1 = b • g)`).
-/
@[expose] noncomputable def bmNotSmulDistinguisher (g : G) : ℕ → G × G → ProbComp Bool :=
  fun _ msg => pure (decide (∃ b : ZMod q, msg.1 = b • g))

open scoped Classical in
/-- When `u ∉ ⟨g⟩`, `bmNotSmulDistinguisher` distinguishes `bmReceiverGame` choices `false` and
`true` with exact advantage `1`. -/
theorem bmReceiver_advantage_eq_one_of_not_smul {g u : G} (hu : ¬ ∃ c : ZMod q, u = c • g)
    (n : ℕ) :
    Game.advantage (bmReceiverGame (q := q) g u false (bmNotSmulDistinguisher (q := q) g) n)
      (bmReceiverGame (q := q) g u true (bmNotSmulDistinguisher (q := q) g) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun r hr => ?_) (fun r hr => ?_)
  · supp_cases hr [bmReceiverGame, Game.withSetup, bmNotSmulDistinguisher, ddhOTReceiverMsg]
      with ⟨_, ⟨b, rfl⟩, rfl⟩
    exact decide_eq_true ⟨b, rfl⟩
  · supp_cases hr [bmReceiverGame, Game.withSetup, bmNotSmulDistinguisher, ddhOTReceiverMsg]
      with ⟨_, ⟨b', rfl⟩, rfl⟩
    refine decide_eq_false fun ⟨b, hb⟩ => hu ⟨b + b', ?_⟩
    change u - b' • g = b • g at hb
    rw [add_smul, ← hb, sub_add_cancel]

end BellareMicali

/-! ### Chou–Orlandi receiver privacy -/

section ChouOrlandi

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- The Chou–Orlandi receiver message experiment for choice `c` against sender message `A`. -/
@[expose] noncomputable def coReceiverGame (g A : G) (c : ZMod q)
    (adversary : ℕ → G → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup ((PMF.uniformOfFintype (ZMod q)).map (coReceiverMsg g A c)) (adversary n)

/-- **Concrete receiver privacy for Chou–Orlandi OT:** whenever `A = a • g`, the receiver's
message distribution is uniform over `⟨g⟩` independent of the choice `c`, giving `0` concrete
advantage over every resource predicate `Within`. -/
theorem coReceiver_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → G → ProbComp Bool) → Prop}
    {g A : G} (hA : ∃ a : ZMod q, A = a • g) (c c' : ZMod q) :
    Game.IndistinguishableWithin (coReceiverGame g A c) (coReceiverGame g A c') Within
      fun _ _ => 0 := by
  intro n r adversary _
  obtain ⟨a, rfl⟩ := hA
  simp only [coReceiverGame, map_coReceiverMsg, Game.advantage_self, le_refl]

open scoped Classical in
/-- Algebraic coset-membership distinguisher for Chou–Orlandi OT at choice `c`. -/
@[expose] noncomputable def coNotSmulDistinguisher (g A : G) (c : ZMod q) :
    ℕ → G → ProbComp Bool :=
  fun _ B => pure (decide (∃ k : ZMod q, B = coReceiverMsg g A c k))

open scoped Classical in
/-- In prime order, when `c ≠ c'` and `A ∉ ⟨g⟩`, `coNotSmulDistinguisher` achieves exact
advantage `1` between choices `c` and `c'`. -/
theorem coReceiver_advantage_eq_one_of_not_smul [Fact q.Prime] {g A : G} {c c' : ZMod q}
    (hc : c ≠ c') (hA : ¬ ∃ t : ZMod q, A = t • g) (n : ℕ) :
    Game.advantage (coReceiverGame g A c (coNotSmulDistinguisher g A c) n)
      (coReceiverGame g A c' (coNotSmulDistinguisher g A c) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun r hr => ?_) (fun r hr => ?_)
  · supp_cases hr [coReceiverGame, Game.withSetup, coNotSmulDistinguisher] with ⟨_, ⟨k, rfl⟩, rfl⟩
    exact decide_eq_true ⟨k, rfl⟩
  · supp_cases hr [coReceiverGame, Game.withSetup, coNotSmulDistinguisher] with ⟨_, ⟨k', rfl⟩, rfl⟩
    exact decide_eq_false fun ⟨k, hk⟩ =>
      hA ((exists_coReceiverMsg_eq_iff g A hc).mp ⟨k, k', hk.symm⟩)

open scoped Classical in
/-- Algebraic zero-test distinguisher `decide (B = 0)` separating choices `0` and `1` when
`g = 0` and `A ≠ 0`, valid for every `[NeZero q]` (not requiring `[Fact q.Prime]`). -/
@[expose] noncomputable def coZeroGenDistinguisher : ℕ → G → ProbComp Bool :=
  fun _ B => pure (decide (B = 0))

open scoped Classical in
/-- When `g = 0` and `A ≠ 0` (for arbitrary `[NeZero q]`), `coZeroGenDistinguisher` distinguishes
choices `0` and `1` with exact advantage `1`. -/
theorem coReceiver_advantage_eq_one_zeroGen {A : G} (hA : A ≠ 0) (n : ℕ) :
    Game.advantage (coReceiverGame (q := q) (0 : G) A 0 coZeroGenDistinguisher n)
      (coReceiverGame (q := q) (0 : G) A 1 coZeroGenDistinguisher n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun r hr => ?_) (fun r hr => ?_)
  · simpa [coReceiverGame, Game.withSetup, coZeroGenDistinguisher, coReceiverMsg] using hr
  · simpa [coReceiverGame, Game.withSetup, coZeroGenDistinguisher, coReceiverMsg, hA] using hr

end ChouOrlandi

end Cslib.Crypto.Protocols.BellareMicaliOT
