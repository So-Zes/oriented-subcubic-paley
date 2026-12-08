import Draft.Core.GateRowsData.AlphaIrreducible11ModesScalarFields1069
import Draft.Core.GateRowsData.ScalarOrbit1x1069Data
import Draft.Core.GateRowsData.ScalarOrbit1x1069Locations
import Draft.Core.GateRowsData.alpha1betaModesScalarFields1069

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1069

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a2 384 117=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1069
