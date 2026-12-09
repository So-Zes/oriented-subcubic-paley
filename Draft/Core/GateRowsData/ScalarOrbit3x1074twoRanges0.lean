module

public import Draft.Core.GateRowsData.BetaIrreducible12ModesScalarFields1074
public import Draft.Core.GateRowsData.ScalarOrbit3x1074Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1074Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1074

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1074

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 640 128=true := by decide +kernel

theorem two768 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 768 128=true := by decide +kernel

theorem two896 : ExceptionBlocks.window twice BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a2 896 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1074
