/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict oracle PPT closure for lowered finite tuples (`OracleComp.pi`)

Provides `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_pi`, lifting a finite
family of uniform strict oracle PPT computations lowered through `ProbOracleComp.lowerWith` along
`OracleComp.pi` under `encFinFn`.

## Main results

* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_pi`: finite-tuple closure of
  `IsOraclePPTOn` under `ProbOracleComp.lowerWith` over any `WordInterface E`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Lowering a finite tuple `OracleComp.pi fun j => f j a` through a `WordInterface E` preserves
uniform strict oracle PPT under `encFinFn`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_pi {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {eA : α ↪ List Bool} {eB : β ↪ List Bool} {lim : α → ℕ} :
    ∀ {k : ℕ} {f : Fin k → α → ProbOracleComp E β},
      (∀ j, IsOraclePPTOn eA eB fun a => ProbOracleComp.lowerWith I (lim a) (f j a)) →
      IsOraclePPTOn eA (encFinFn k eB) fun a =>
        ProbOracleComp.lowerWith I (lim a) (OracleComp.pi fun j => f j a)
  | 0, _, _ => I.isOraclePPTOn_lowerWith_pure (ComputableInPolyTime.const _)
  | k + 1, _, hf => by
    have _ : ComputableInPolyTime (List.ofFn : (Fin k → β) → List β)
        (encFinFn k eB) (encList eB) := .of_eq fun _ => rfl
    have hcons : ComputableInPolyTime (fun p : (α × β) × (Fin k → β) => Fin.cons p.1.2 p.2)
        (encProd (encProd eA eB) (encFinFn k eB)) (encFinFn (k + 1) eB) :=
      (show ComputableInPolyTime (fun p : (α × β) × (Fin k → β) => p.1.2 :: List.ofFn p.2)
        (encProd (encProd eA eB) (encFinFn k eB)) (encList eB) by realize_ppt).of_enc_eq
        fun ⟨⟨_, _⟩, _⟩ => by simp only [encFinFn_apply, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ]
    refine I.isOraclePPTOn_lowerWith_bind (hf 0) ?_
    exact (((I.isOraclePPTOn_lowerWith_pi fun j => hf j.succ).preprocess
      (ComputableInPolyTime.fst eA eB)).map_with (f := fun p b => Fin.cons p.2 b) hcons).of_eq
      fun _ => by rw [ProbOracleComp.lowerWith_map]

end Cslib.Crypto.Protocols.UC

end
