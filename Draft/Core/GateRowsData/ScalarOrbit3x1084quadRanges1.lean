module

public import Draft.Core.GateRowsData.BetaIrreducible25ModesScalarFields1084
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1084

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1084

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1408 128=true := by decide +kernel

theorem quad1536 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1536 128=true := by decide +kernel

theorem quad1664 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1664 128=true := by decide +kernel

theorem quad1792 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1792 128=true := by decide +kernel

theorem quad1920 : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 1920 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1084
