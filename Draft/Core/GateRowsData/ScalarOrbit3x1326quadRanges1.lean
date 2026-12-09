module

public import Draft.Core.GateRowsData.BetaIrreducible7ModesScalarFields1326
public import Draft.Core.GateRowsData.ScalarOrbit3x1326Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1326Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1326

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1326

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible7ModesScalarFields1326.values beta1betaModesScalarFields1326.values a4 1024 19=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1326
