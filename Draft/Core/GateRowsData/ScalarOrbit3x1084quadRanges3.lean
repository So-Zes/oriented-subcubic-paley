import Draft.Core.GateRowsData.BetaIrreducible25ModesScalarFields1084
import Draft.Core.GateRowsData.ScalarOrbit3x1084Data
import Draft.Core.GateRowsData.ScalarOrbit3x1084Locations
import Draft.Core.GateRowsData.beta1betaModesScalarFields1084

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1084

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad3072 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 3072 33=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1084
