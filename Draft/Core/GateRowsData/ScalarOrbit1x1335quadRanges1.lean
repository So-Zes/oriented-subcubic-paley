module

public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1335
public import Draft.Core.GateRowsData.ScalarOrbit1x1335Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1335Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1335

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1335

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1408 128=true := by decide +kernel

theorem quad1536 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1536 128=true := by decide +kernel

theorem quad1664 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a4 1664 71=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1335
