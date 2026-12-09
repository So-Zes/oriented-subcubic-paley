module

public import Draft.Core.GateRowsData.BetaIrreducible4ModesScalarFields1116
public import Draft.Core.GateRowsData.ScalarOrbit3x1116Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1116Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1116

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1116

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a2 1152 40=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1116
