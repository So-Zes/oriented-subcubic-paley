module

public import Draft.Core.GateRowsData.BetaIrreducible2ModesScalarFields3492
public import Draft.Core.GateRowsData.ScalarOrbit3x3492Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3492Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3492

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3492

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id BetaIrreducible2ModesScalarFields3492.values beta1betaModesScalarFields3492.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id BetaIrreducible2ModesScalarFields3492.values beta1betaModesScalarFields3492.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id BetaIrreducible2ModesScalarFields3492.values beta1betaModesScalarFields3492.values a1 1280 128=true := by decide +kernel

theorem one1408 : ExceptionBlocks.window id BetaIrreducible2ModesScalarFields3492.values beta1betaModesScalarFields3492.values a1 1408 128=true := by decide +kernel

theorem one1536 : ExceptionBlocks.window id BetaIrreducible2ModesScalarFields3492.values beta1betaModesScalarFields3492.values a1 1536 21=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3492
