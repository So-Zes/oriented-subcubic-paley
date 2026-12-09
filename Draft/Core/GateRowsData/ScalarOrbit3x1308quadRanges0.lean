module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields1308
public import Draft.Core.GateRowsData.ScalarOrbit3x1308Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1308Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1308

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1308

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 384 128=true := by decide +kernel

theorem quad512 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 512 128=true := by decide +kernel

theorem quad640 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 640 58=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1308
