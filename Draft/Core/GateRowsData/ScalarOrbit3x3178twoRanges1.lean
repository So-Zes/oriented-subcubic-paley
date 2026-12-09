module

public import Draft.Core.GateRowsData.BetaIrreducible22ModesScalarFields3178
public import Draft.Core.GateRowsData.ScalarOrbit3x3178Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3178Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3178

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3178

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible22ModesScalarFields3178.values beta1betaModesScalarFields3178.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice BetaIrreducible22ModesScalarFields3178.values beta1betaModesScalarFields3178.values a2 1152 19=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3178
