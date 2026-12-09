module

public import Draft.Core.GateRowsData.BetaIrreducible17ModesScalarFields3484
public import Draft.Core.GateRowsData.ScalarOrbit3x3484Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3484Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3484

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3484

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 640 128=true := by decide +kernel

theorem two768 : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3484.values beta1betaModesScalarFields3484.values a2 768 68=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3484
