import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1335
import Draft.Core.GateRowsData.ScalarOrbit1x1335Data
import Draft.Core.GateRowsData.ScalarOrbit1x1335Locations
import Draft.Core.GateRowsData.alpha1betaModesScalarFields1335

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1335

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 640 128=true := by decide +kernel

theorem two768 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 768 128=true := by decide +kernel

theorem two896 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a2 896 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1335
