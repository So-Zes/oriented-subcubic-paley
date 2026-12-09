module

public import Draft.Core.GateRowsData.BetaIrreducible19ModesScalarFields1108
public import Draft.Core.GateRowsData.ScalarOrbit3x1108Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1108Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1108

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1108

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 512 73=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1108
