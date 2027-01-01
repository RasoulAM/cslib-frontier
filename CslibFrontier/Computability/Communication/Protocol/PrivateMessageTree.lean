/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Local message distributions

In a finite two-party message tree, each node assigns a speaker and a prefix-free codebook.
Given their own input, that speaker samples a word and follows its continuation. The leaf
gives the answer. Concatenating the chosen words records exactly the bits sent.
-/

public section

namespace Cslib.Communication

/-- A finite tree with fixed leaf labels, in which at each node the designated sender samples
a child using only their own input. The prefix-free codewords are the transmitted messages.
Successive senders need not alternate. -/
inductive PrivateMessageTree (X Y Z : Type*) where
  /-- Return the fixed output with no further message. -/
  | output (z : Z)
  /-- Alice selects a prefix-free message, then runs the matching continuation. -/
  | alice {n : ℕ} (code : Fin (n + 1) ↪ List Bool)
      (prefixFree : InformationTheory.IsPrefixFree (Set.range code))
      (send : X → PMF (Fin (n + 1))) (next : Fin (n + 1) → PrivateMessageTree X Y Z)
  /-- Bob selects a prefix-free message, then runs the matching continuation. -/
  | bob {n : ℕ} (code : Fin (n + 1) ↪ List Bool)
      (prefixFree : InformationTheory.IsPrefixFree (Set.range code))
      (send : Y → PMF (Fin (n + 1))) (next : Fin (n + 1) → PrivateMessageTree X Y Z)

namespace PrivateMessageTree

variable {X Y Z : Type*}

/-- Every branch has `k` message turns, alternating speakers from the designated first speaker
(`true` for Alice). An empty message counts as a turn, but sends no bits. -/
@[expose] def HasAlternatingTurns : PrivateMessageTree X Y Z → Bool → ℕ → Prop
  | .output _, _, k => k = 0
  | .alice _ _ _ next, true, k + 1 => ∀ i, (next i).HasAlternatingTurns false k
  | .bob _ _ _ next, false, k + 1 => ∀ i, (next i).HasAlternatingTurns true k
  | _, _, _ => False

/-- Maximum bit count of a path in the tree, including paths of probability zero. -/
@[expose] def comm : PrivateMessageTree X Y Z → ℕ
  | .output _ => 0
  | .alice code _ _ next | .bob code _ _ next =>
    Finset.univ.sup fun i => (code i).length + (next i).comm

/-- The joint law of all sent bits and the leaf answer on fixed inputs. -/
@[expose] noncomputable def runLaw : PrivateMessageTree X Y Z → X → Y → PMF (List Bool × Z)
  | .output z, _, _ => PMF.pure ([], z)
  | .alice code _ send next, x, y =>
    (send x).bind fun i => ((next i).runLaw x y).map fun (tail, z) => (code i ++ tail, z)
  | .bob code _ send next, x, y =>
    (send y).bind fun i => ((next i).runLaw x y).map fun (tail, z) => (code i ++ tail, z)

end PrivateMessageTree

end Cslib.Communication
