module

public import Draft.Core.GateRowsData.BetaIrreducible27ModesScalarFields1066
public import Draft.Core.GateRowsData.ScalarOrbit3x1066Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1066Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1066

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1066

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad2048 : ExceptionBlocks.window four BetaIrreducible27ModesScalarFields1066.values beta1betaModesScalarFields1066.values a4 2048 77=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1066
