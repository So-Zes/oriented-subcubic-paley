module

public import Draft.Core.GateRowsData.BetaIrreducible24ModesScalarFields3244
public import Draft.Core.GateRowsData.ScalarOrbit3x3244Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3244Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3244

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3244

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible24ModesScalarFields3244.values beta1betaModesScalarFields3244.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice BetaIrreducible24ModesScalarFields3244.values beta1betaModesScalarFields3244.values a2 1152 128=true := by decide +kernel

theorem two1280 : ExceptionBlocks.window twice BetaIrreducible24ModesScalarFields3244.values beta1betaModesScalarFields3244.values a2 1280 128=true := by decide +kernel

theorem two1408 : ExceptionBlocks.window twice BetaIrreducible24ModesScalarFields3244.values beta1betaModesScalarFields3244.values a2 1408 128=true := by decide +kernel

theorem two1536 : ExceptionBlocks.window twice BetaIrreducible24ModesScalarFields3244.values beta1betaModesScalarFields3244.values a2 1536 71=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3244
