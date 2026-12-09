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

theorem quad3072 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3072 128=true := by decide +kernel

theorem quad3200 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3200 128=true := by decide +kernel

theorem quad3328 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3328 128=true := by decide +kernel

theorem quad3456 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3456 128=true := by decide +kernel

theorem quad3584 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3584 128=true := by decide +kernel

theorem quad3712 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3712 128=true := by decide +kernel

theorem quad3840 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3840 128=true := by decide +kernel

theorem quad3968 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a4 3968 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3252
