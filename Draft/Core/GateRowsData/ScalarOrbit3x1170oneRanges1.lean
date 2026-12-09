module

public import Draft.Core.GateRowsData.BetaIrreducible3ModesScalarFields1170
public import Draft.Core.GateRowsData.ScalarOrbit3x1170Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1170Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1170

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1170

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1280 128=true := by decide +kernel

theorem one1408 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1408 128=true := by decide +kernel

theorem one1536 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1536 128=true := by decide +kernel

theorem one1664 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1664 128=true := by decide +kernel

theorem one1792 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1792 128=true := by decide +kernel

theorem one1920 : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1170.values beta1betaModesScalarFields1170.values a1 1920 63=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1170
