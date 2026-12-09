module

public import Draft.Core.GateRowsData.BetaIrreducible21ModesScalarFields2548
public import Draft.Core.GateRowsData.ScalarOrbit3x2548Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2548Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2548

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2548

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id BetaIrreducible21ModesScalarFields2548.values beta1betaModesScalarFields2548.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id BetaIrreducible21ModesScalarFields2548.values beta1betaModesScalarFields2548.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id BetaIrreducible21ModesScalarFields2548.values beta1betaModesScalarFields2548.values a1 1280 54=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2548
