module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields3252
public import Draft.Core.GateRowsData.ScalarOrbit3x3252Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3252Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3252

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3252

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one3072 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3072 128=true := by decide +kernel

theorem one3200 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3200 128=true := by decide +kernel

theorem one3328 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3328 128=true := by decide +kernel

theorem one3456 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3456 128=true := by decide +kernel

theorem one3584 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3584 128=true := by decide +kernel

theorem one3712 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3712 128=true := by decide +kernel

theorem one3840 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3840 128=true := by decide +kernel

theorem one3968 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 3968 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3252
