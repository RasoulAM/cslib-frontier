/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserTables8
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserTables16

/-!
# Checking the value table of `W^{⊗ 16}`

The edge and node conditions of the generated table
`Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData16`, and the validity of the top
certificate `Cslib.Circuits.Arithmetic.MatrixMultiplication.wCertTop`, decided by kernel
evaluation of rational arithmetic.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.wLevelData16_nodeOK`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.wCertTop_valid`.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- The edge entries of the table of `W^{⊗ 16}`. -/
theorem wLevelData16_edgeOK : wLevelData16.EdgeOK 16 := by decide +kernel

/-- The certificates of the table of `W^{⊗ 16}`. -/
theorem wLevelData16_nodeOK : wLevelData16.NodeOK wLevelData8 8 := by decide +kernel

/-- The top certificate: the laser method on all blocks of `W^{⊗ 16}`. -/
theorem wCertTop_valid :
    wCertTop.Valid 16 (fun _ _ _ => true) (fun i j k => wLevelData16.tbl (i, j, k)) := by
  decide +kernel

end Cslib.Circuits.Arithmetic.MatrixMultiplication
