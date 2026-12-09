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

theorem two3072 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3072 128=true := by decide +kernel

theorem two3200 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3200 128=true := by decide +kernel

theorem two3328 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3328 128=true := by decide +kernel

theorem two3456 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3456 128=true := by decide +kernel

theorem two3584 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3584 128=true := by decide +kernel

theorem two3712 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 3712 42=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3250
