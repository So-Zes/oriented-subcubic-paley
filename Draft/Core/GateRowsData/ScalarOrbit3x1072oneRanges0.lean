module

public import Draft.Core.GateRowsData.BetaIrreducible23ModesScalarFields1072
public import Draft.Core.GateRowsData.ScalarOrbit3x1072Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1072Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1072

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1072

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id BetaIrreducible23ModesScalarFields1072.values beta1betaModesScalarFields1072.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible23ModesScalarFields1072.values beta1betaModesScalarFields1072.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible23ModesScalarFields1072.values beta1betaModesScalarFields1072.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible23ModesScalarFields1072.values beta1betaModesScalarFields1072.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible23ModesScalarFields1072.values beta1betaModesScalarFields1072.values a1 512 51=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1072
