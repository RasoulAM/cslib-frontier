/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen

/-!
# External query bounds from polynomial request cost

Library infrastructure (no cited result) toward `#10521`: an environment whose total
`WordInterface.requestCost` per execution is bounded by a polynomial-time computable function of
`(1^κ, z)` (`Cslib.Crypto.Protocols.UC.HasPolyRequestCost`) makes at most polynomially many
external oracle queries (`Cslib.ProbOracleComp.IsQueryBounded`, private coins uncharged) on every
auxiliary input `z` in the support of a uniform strict-PPT sampler `draw`.

Unlike an input-independent `Environment.PolyBounded` call bound, `HasPolyRequestCost` is allowed
to grow polynomially with `z.length`, and `draw` supplies the polynomial-in-`κ` bound on
`z.length`. Each external query contributes at least `1` to `WordInterface.requestCost` while
private coin draws contribute `0`, so the request-cost bound transfers directly to
`ProbOracleComp.IsQueryBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_polynomiallyBounded_calls_of_requestCost`: turns a uniform
  `HasPolyRequestCost` bound and a strict-PPT auxiliary-input sampler into a polynomially bounded
  external-query schedule.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- An environment whose `WordInterface.requestCost` per run is bounded by a polynomial-time
computable function of `(1^κ, z)` makes at most polynomially many external calls
(`ProbOracleComp.IsQueryBounded`, private coins uncharged) across the support of any uniform
strict-PPT auxiliary-input sampler `draw`. -/
theorem exists_polynomiallyBounded_calls_of_requestCost {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {Z : Environment n I O Q R} (hcost : HasPolyRequestCost party control Z)
    {draw : ℕ → ProbComp (List Bool)} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧
      ∀ κ, ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (q κ) := by
  obtain ⟨B, hB, hZ⟩ := hcost
  obtain ⟨c, d, hBle⟩ := hB.polyBounded.exists_le
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  refine ⟨fun κ => c * (2 * κ + cD * (κ + 1) ^ dD + 3) ^ d, by fun_prop, fun κ z hz => ?_⟩
  have hz' : z.length ≤ cD * (κ + 1) ^ dD := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
  have hcalls : ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z)) := (hZ κ z).of_le fun q => by
    cases q <;> simp [WordInterface.requestCost]
  refine hcalls.mono ((hBle (κ, z)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
  enc_len

end Cslib.Crypto.Protocols.UC
