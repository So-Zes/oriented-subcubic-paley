module

public import Draft.Core.GateRowsData.BetaIrreducible0ModesScalarFields3348
public import Draft.Core.GateRowsData.ScalarOrbit3x3348Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3348Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3348

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3348

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a2 1152 128=true := by decide +kernel

theorem two1280 : ExceptionBlocks.window twice BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a2 1280 128=true := by decide +kernel

theorem two1408 : ExceptionBlocks.window twice BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a2 1408 30=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3348
