module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields3090
public import Draft.Core.GateRowsData.ScalarOrbit3x3090Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3090Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3090

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3090

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 384 128=true := by decide +kernel

theorem quad512 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 512 81=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3090
