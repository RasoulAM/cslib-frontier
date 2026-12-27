/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserTables8

/-!
# Checking the value tables of `W^{⊗ 2}`, `W^{⊗ 4}` and `W^{⊗ 8}`

The edge and node conditions of the generated tables
`Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData2`,
`Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData4` and
`Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData8`, decided by kernel evaluation of
rational arithmetic.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData8_nodeOK`.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- The edge entries of the table of `W^{⊗ 2}`. -/
theorem wLevelData2_edgeOK : wLevelData2.EdgeOK 2 := by decide +kernel

/-- The edge entries of the table of `W^{⊗ 4}`. -/
theorem wLevelData4_edgeOK : wLevelData4.EdgeOK 4 := by decide +kernel

/-- The edge entries of the table of `W^{⊗ 8}`. -/
theorem wLevelData8_edgeOK : wLevelData8.EdgeOK 8 := by decide +kernel

/-- The certificates of the table of `W^{⊗ 4}`. -/
theorem wLevelData4_nodeOK : wLevelData4.NodeOK wLevelData2 2 := by decide +kernel

/-- The certificates of the table of `W^{⊗ 8}`. -/
theorem wLevelData8_nodeOK : wLevelData8.NodeOK wLevelData4 4 := by decide +kernel

end Cslib.Circuits.Arithmetic.MatrixMultiplication
