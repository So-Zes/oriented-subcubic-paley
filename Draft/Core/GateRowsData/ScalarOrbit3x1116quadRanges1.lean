import Draft.Core.GateRowsData.BetaIrreducible4ModesScalarFields1116
import Draft.Core.GateRowsData.ScalarOrbit3x1116Data
import Draft.Core.GateRowsData.ScalarOrbit3x1116Locations
import Draft.Core.GateRowsData.beta1betaModesScalarFields1116

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1116

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a4 1152 40=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1116
