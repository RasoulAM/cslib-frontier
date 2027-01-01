/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.Product.Reindex

/-!
# Sampling private coin trees of randomized oracle programs

Provides a closed `ProbComp` sampler `Cslib.ProbOracleComp.sampleCoins` for the finite private coin
tree `Cslib.ProbOracleComp.Coins prog` and proves that it implements `Cslib.ProbOracleComp.coinLaw`
(`Cslib.ProbOracleComp.eval_sampleCoins`).

Kept separate from `CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing` so `Vector` stays out
of `CoinFixing`'s public import header.

## Main definitions

* `Cslib.ProbOracleComp.sampleCoins`: closed `ProbComp` sampler for `ProbOracleComp.Coins`.

## Main results

* `Cslib.ProbOracleComp.eval_sampleCoins`: `sampleCoins` evaluates to `coinLaw`.
-/

namespace Cslib.ProbOracleComp

open Cslib.Probability

/-- Closed `ProbComp` sampler for the finite private coin tree `ProbOracleComp.Coins prog`. -/
@[expose] public noncomputable def sampleCoins {Query α : Type} {spec : Query → Type}
    [∀ q, Fintype (spec q)] :
    (prog : ProbOracleComp spec α) → ProbComp (ProbOracleComp.Coins prog)
  | .pure _ => pure PUnit.unit
  | .liftBind q cont =>
    match q with
    | .inl k => do
      let c ← ProbComp.unifFin k
      let ω ← sampleCoins (cont c)
      return ⟨c, ω⟩
    | .inr q =>
      (Equiv.piCongrLeft (fun y => ProbOracleComp.Coins (cont y))
        (Fintype.equivFin (spec q)).symm) <$>
        OracleComp.pi (fun i => sampleCoins (cont ((Fintype.equivFin (spec q)).symm i)))

/-- `sampleCoins prog` evaluates to `ProbOracleComp.coinLaw prog`. -/
public theorem eval_sampleCoins {Query α : Type} {spec : Query → Type}
    [∀ q, Fintype (spec q)] (prog : ProbOracleComp spec α) :
    ProbComp.eval (sampleCoins prog) = ProbOracleComp.coinLaw prog := by
  induction prog with
  | pure a =>
    change ProbComp.eval (pure PUnit.unit) = ProbOracleComp.coinLaw (pure a)
    simp
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      rw [ProbOracleComp.coinLaw_liftBind_inl]
      change ProbComp.eval (ProbComp.unifFin k >>= fun c =>
        sampleCoins (cont c) >>= fun ω =>
          pure (⟨c, ω⟩ : (c : Fin (k + 1)) × ProbOracleComp.Coins (cont c))) = _
      rw [ProbComp.eval_bind, ProbComp.eval_unifFin]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      rw [ProbComp.eval_bind, ih c, ← PMF.bind_pure_comp]
      simp only [ProbComp.eval_pure, Function.comp_def]
    | inr q =>
      let e := (Fintype.equivFin (spec q)).symm
      let P := fun y : spec q => ProbOracleComp.Coins (cont y)
      rw [ProbOracleComp.coinLaw_liftBind_inr]
      change ProbComp.eval ((⇑(Equiv.piCongrLeft P e)) <$>
        OracleComp.pi (fun i => sampleCoins (cont (e i)))) = _
      rw [ProbComp.eval_map, ProbComp.eval_pi]
      simp_rw [ih]
      have hre := Probability.PMF.pi_map_piCongrLeft_symm
        (fun y : spec q => ProbOracleComp.coinLaw (cont y)) e
      rw [← hre, PMF.map_comp]
      simpa only [P, Equiv.self_comp_symm] using PMF.map_id _

end Cslib.ProbOracleComp
