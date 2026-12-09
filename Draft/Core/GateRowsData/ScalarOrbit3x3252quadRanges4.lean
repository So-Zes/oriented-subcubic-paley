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

theorem quad4096 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4096 128=true := by decide +kernel

theorem quad4224 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4224 128=true := by decide +kernel

theorem quad4352 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4352 128=true := by decide +kernel

theorem quad4480 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4480 128=true := by decide +kernel

theorem quad4608 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4608 128=true := by decide +kernel

theorem quad4736 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 4736 42=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3252
