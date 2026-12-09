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

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1152 128=true := by decide +kernel

theorem two1280 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1280 128=true := by decide +kernel

theorem two1408 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1408 128=true := by decide +kernel

theorem two1536 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1536 128=true := by decide +kernel

theorem two1664 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1664 128=true := by decide +kernel

theorem two1792 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1792 128=true := by decide +kernel

theorem two1920 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 1920 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1084
