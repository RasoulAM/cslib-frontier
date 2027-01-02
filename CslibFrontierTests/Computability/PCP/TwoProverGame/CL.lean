/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.CL.SamplerClosure

/-!
# Smoke and non-vacuity tests for conditionally linear functions and samplers

Exercises the `Cslib.PCP.CL` interface end-to-end: canonical `dec_inductive` query round-trips and
malformed-input rejection, `MultiTapeTM`-backed 9-level `CLSampler clLevels` existence and
end-to-end direct-sum/anchoring/marginalization/reindex closure, and exact distributional
agreement with `Cslib.Probability.PMF.anchorPair`.
-/

namespace CslibFrontierTests.Computability.PCP.TwoProverGame.CL

open Cslib.PCP.CL Turing.MultiTapeTM
open scoped unitInterval

example :
    decCLQuery.decode (encCLQuery .dimension) = .dimension ∧
      decCLQuery.decode (encCLQuery (.marginal .alice 3 [true, false])) =
        .marginal .alice 3 [true, false] ∧
      decCLQuery.decode (encCLQuery (.linear .bob 2 [false] [true])) =
        .linear .bob 2 [false] [true] ∧
      decCLQuery.decode (encCLQuery (.factor .alice 9 [true, true])) =
        .factor .alice 9 [true, true] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact decCLQuery.decode_enc _
  · exact decCLQuery.decode_enc _
  · exact decCLQuery.decode_enc _
  · exact decCLQuery.decode_enc _

example :
    partialDecCLQuery.decode [] = none ∧
      partialDecCLQuery.decode [true] = none ∧
      partialDecCLQuery.decode (encCLQuery .dimension ++ [true]) = none := by
  decide

example (S₁ S₂ : CLSampler 7) (k : ℕ) (idx : ℕ → ℕ) {T₁ T₂ : ℕ → ℕ} {d₁ d₂ : ℕ}
    (h1 : S₁.TimeBound T₁ d₁) (h2 : S₂.TimeBound T₂ d₂)
    (hT₁ : ComputableInPolyTime T₁ encNat encNat)
    (hT₂ : ComputableInPolyTime T₂ encNat encNat)
    (hidx : ComputableInPolyTime idx encNat encNat) :
    ∃ (S : CLSampler clLevels) (T : ℕ → ℕ) (deg : ℕ),
      (∀ n, S.dim n = 2 + (S₁.dim (idx n) + S₂.dim (idx n))) ∧
      S.TimeBound T deg ∧ ComputableInPolyTime T encNat encNat := by
  obtain ⟨S_ds, C₁, K₁, d₁', ⟨hdim₁, -⟩, hbd₁⟩ := S₁.exists_directSum S₂ h1 h2 hT₁ hT₂
  have hT_ds := computableInPolyTime_polyClock_add hT₁ hT₂ C₁ K₁
  obtain ⟨S_anc, C₂, K₂, d₂', ⟨hdim₂, -⟩, hbd₂⟩ := S_ds.exists_anchor hbd₁ hT_ds
  have hT_anc := computableInPolyTime_polyClock hT_ds C₂ K₂
  obtain ⟨S_marg, C₃, K₃, d₃', ⟨hdim₃, -⟩, hbd₃⟩ := S_anc.exists_marginalize k hbd₂ hT_anc
  have hT_marg := computableInPolyTime_polyClock hT_anc C₃ K₃
  obtain ⟨S_re, C₄, K₄, d₄', ⟨hdim₄, -⟩, hbd₄⟩ := S_marg.exists_reindex idx hbd₃ hT_marg hidx
  refine ⟨S_re, _, d₄', fun n => ?_, hbd₄, computableInPolyTime_polyClock (hT_marg.comp hidx) C₄ K₄⟩
  rw [congrFun hdim₄ n, congrFun hdim₃ (idx n), congrFun hdim₂ (idx n), congrFun hdim₁ (idx n)]

example {s ℓ : ℕ} (P Q : CLFun (ZMod 2) (Fin s) ℓ) :
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    (clDist (P.anchor .alice).eval (Q.anchor .bob).eval).map
      (fun p => (decodeAnchor .alice p.1, decodeAnchor .bob p.2)) =
    Cslib.Probability.PMF.anchorPair (clDist P.eval Q.eval) half half := by
  intro half
  exact clDist_anchor_eq_anchorPair P Q rfl

end CslibFrontierTests.Computability.PCP.TwoProverGame.CL
