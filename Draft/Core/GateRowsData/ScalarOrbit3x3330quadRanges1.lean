module

public import Draft.Core.GateRowsData.BetaIrreducible2ModesScalarFields3330
public import Draft.Core.GateRowsData.ScalarOrbit3x3330Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3330Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3330

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3330

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible2ModesScalarFields3330.values beta1betaModesScalarFields3330.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible2ModesScalarFields3330.values beta1betaModesScalarFields3330.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four BetaIrreducible2ModesScalarFields3330.values beta1betaModesScalarFields3330.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four BetaIrreducible2ModesScalarFields3330.values beta1betaModesScalarFields3330.values a4 1408 128=true := by decide +kernel

theorem quad1536 : ExceptionBlocks.window four BetaIrreducible2ModesScalarFields3330.values beta1betaModesScalarFields3330.values a4 1536 107=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3330
