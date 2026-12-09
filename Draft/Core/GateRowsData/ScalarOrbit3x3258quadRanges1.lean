module

public import Draft.Core.GateRowsData.BetaIrreducible4ModesScalarFields3258
public import Draft.Core.GateRowsData.ScalarOrbit3x3258Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3258Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3258

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3258

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a4 1280 78=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3258
