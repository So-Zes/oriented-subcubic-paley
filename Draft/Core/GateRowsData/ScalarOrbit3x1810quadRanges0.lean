module

public import Draft.Core.GateRowsData.BetaIrreducible18ModesScalarFields1810
public import Draft.Core.GateRowsData.ScalarOrbit3x1810Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1810Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1810

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1810

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 384 128=true := by decide +kernel

theorem quad512 : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 512 85=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1810
