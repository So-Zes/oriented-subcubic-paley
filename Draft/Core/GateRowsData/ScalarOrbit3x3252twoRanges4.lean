module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields3252
public import Draft.Core.GateRowsData.ScalarOrbit3x3252Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3252Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3252

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3252

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two4096 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4096 128=true := by decide +kernel

theorem two4224 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4224 128=true := by decide +kernel

theorem two4352 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4352 128=true := by decide +kernel

theorem two4480 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4480 128=true := by decide +kernel

theorem two4608 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4608 128=true := by decide +kernel

theorem two4736 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3252.values beta1betaModesScalarFields3252.values a2 4736 42=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3252
