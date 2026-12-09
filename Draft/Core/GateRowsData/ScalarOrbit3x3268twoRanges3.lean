module

public import Draft.Core.GateRowsData.BetaIrreducible18ModesScalarFields3268
public import Draft.Core.GateRowsData.ScalarOrbit3x3268Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3268Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3268

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3268

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two3072 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3072 128=true := by decide +kernel

theorem two3200 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3200 128=true := by decide +kernel

theorem two3328 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3328 128=true := by decide +kernel

theorem two3456 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3456 128=true := by decide +kernel

theorem two3584 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3584 128=true := by decide +kernel

theorem two3712 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3712 128=true := by decide +kernel

theorem two3840 : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields3268.values beta1betaModesScalarFields3268.values a2 3840 112=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3268
