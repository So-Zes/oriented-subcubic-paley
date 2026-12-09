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

theorem one0 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 640 58=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1308
