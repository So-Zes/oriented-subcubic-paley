module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields3090
public import Draft.Core.GateRowsData.ScalarOrbit3x3090Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3090Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3090

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3090

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 512 81=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3090
