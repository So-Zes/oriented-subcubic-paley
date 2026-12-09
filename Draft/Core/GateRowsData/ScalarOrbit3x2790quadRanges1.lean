module

public import Draft.Core.GateRowsData.BetaIrreducible3ModesScalarFields2790
public import Draft.Core.GateRowsData.ScalarOrbit3x2790Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2790Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2790

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2790

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1408 128=true := by decide +kernel

theorem quad1536 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1536 128=true := by decide +kernel

theorem quad1664 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1664 128=true := by decide +kernel

theorem quad1792 : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2790.values beta1betaModesScalarFields2790.values a4 1792 36=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2790
