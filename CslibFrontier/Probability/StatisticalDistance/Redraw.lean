/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Conditioning
public import Cslib.Probability.StatisticalDistance

/-!
# Redrawing a hidden coordinate

`dist_bind_conditionalSnd_le_of_redraw` bounds the cost of resampling a response using
only an observation of the input.
-/

public section

namespace Cslib.Probability.PMF

/-- Suppose a prior `P` can be reconstructed by observing `proj` and drawing the missing data
from `K`. Compare `J` with drawing an input from `P` and sampling a response from `J` given
only the observation. After redrawing the missing data in `J`, only the observation laws differ. -/
theorem dist_bind_conditionalSnd_le_of_redraw {Q S A B : Type*}
    [Fintype Q] [Fintype S] [Fintype A] (J : PMF (Q × S)) (P : PMF Q)
    (proj : Q → A) (rebuild : A → B → Q) (hproj : ∀ a b, proj (rebuild a b) = a)
    (K : A → PMF B) (hK : (P.map proj).bind (fun a => (K a).map (rebuild a)) = P) :
    dist J (P.bind fun q => (conditionalSnd (J.map (Prod.map proj id)) (proj q)).map (q, ·)) ≤
      dist J ((J.map (Prod.map proj id)).bind fun (a, s) => (K a).map fun b =>
        (rebuild a b, s)) + dist ((J.map Prod.fst).map proj) (P.map proj) := by
  set M := J.map (Prod.map proj id)
  let Λ (a : A) := (conditionalSnd M a).bind fun s => (K a).map fun b => (rebuild a b, s)
  have hR : (M.bind fun (a, s) => (K a).map fun b => (rebuild a b, s)) =
      (M.map Prod.fst).bind Λ := by
    conv_lhs => rw [← bind_conditionalSnd M]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Λ]
  have hT : (P.bind fun q => (conditionalSnd M (proj q)).map (q, ·)) = (P.map proj).bind Λ := by
    conv_lhs => rw [← hK]
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    simp only [PMF.bind_map, Function.comp_def, hproj, Λ]
    exact PMF.bind_comm (K a) (conditionalSnd M a) (fun b s => PMF.pure (rebuild a b, s))
  have hM : M.map Prod.fst = (J.map Prod.fst).map proj := by simp only [M, PMF.map_comp]; rfl
  rw [hR, hT, hM]
  exact (dist_triangle J (((J.map Prod.fst).map proj).bind Λ) _).trans
    (add_le_add le_rfl (dist_bind_le _ _ Λ))

end Cslib.Probability.PMF
