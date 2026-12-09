module

public import Draft.Core.GateRowsData.BetaIrreducible25ModesScalarFields1084
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1084

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1084

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two3072 : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 3072 33=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1084
