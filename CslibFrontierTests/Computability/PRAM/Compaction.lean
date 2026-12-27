/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PRAM.Compact
meta import CslibFrontier.Computability.PRAM.Compact

/-!
# Inclusive ranks and stable compaction

The output overlaps the old mask. Only indices 1 and 4 have valid payloads.
One case selects both of them and another leaves all five lanes inactive.
-/

-- Local executable checks.
set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.PRAM.Compaction

open Cslib.PRAM

private def run (select : Bool) (rule : WriteRule) : Option (List ℕ × List ℕ) := do
  let mask : Block 5 15 := ⟨0, by decide⟩
  let sums : Block 5 15 := ⟨5, by decide⟩
  let scratch : Block 5 15 := ⟨10, by decide⟩
  let mem : Memory 15 4 := fun i =>
    if select && (i.val % 5 == 1 || i.val % 5 == 4) then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let payload (j : Fin 5) : Expr :=
    if select && (j == 1 || j == 4) then .literal j.val else .load (.literal 15)
  let prog : Program 5 := (sums.prefixSum scratch).seq (compact mask sums mask payload)
  let out ← prog.run rule mem
  let read (b : Block 5 15) := List.ofFn fun i => (out.memory (b.cell i)).val
  return (read sums, read mask)

#guard run true .crew == some ([0, 1, 1, 1, 2], [1, 4, 0, 0, 1])
#guard run false .minCrcw == some ([0, 0, 0, 0, 0], [0, 0, 0, 0, 0])

end CslibFrontierTests.PRAM.Compaction
