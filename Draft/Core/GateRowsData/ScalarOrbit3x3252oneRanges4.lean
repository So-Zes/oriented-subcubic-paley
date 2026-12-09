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

theorem one4096 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4096 128=true := by decide +kernel

theorem one4224 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4224 128=true := by decide +kernel

theorem one4352 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4352 128=true := by decide +kernel

theorem one4480 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4480 128=true := by decide +kernel

theorem one4608 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4608 128=true := by decide +kernel

theorem one4736 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a1 4736 42=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3252
