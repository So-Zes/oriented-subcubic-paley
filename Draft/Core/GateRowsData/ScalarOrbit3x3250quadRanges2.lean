module

public import Draft.Core.GateRowsData.BetaIrreducible20ModesScalarFields3250
public import Draft.Core.GateRowsData.ScalarOrbit3x3250Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3250Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3250

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3250

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad2048 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2048 128=true := by decide +kernel

theorem quad2176 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2176 128=true := by decide +kernel

theorem quad2304 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2304 128=true := by decide +kernel

theorem quad2432 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2432 128=true := by decide +kernel

theorem quad2560 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2560 128=true := by decide +kernel

theorem quad2688 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2688 128=true := by decide +kernel

theorem quad2816 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2816 128=true := by decide +kernel

theorem quad2944 : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 2944 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3250
