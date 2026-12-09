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

theorem two2048 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2048 128=true := by decide +kernel

theorem two2176 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2176 128=true := by decide +kernel

theorem two2304 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2304 128=true := by decide +kernel

theorem two2432 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2432 128=true := by decide +kernel

theorem two2560 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2560 128=true := by decide +kernel

theorem two2688 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2688 128=true := by decide +kernel

theorem two2816 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2816 128=true := by decide +kernel

theorem two2944 : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 2944 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3250
