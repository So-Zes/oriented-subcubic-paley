module

public import Draft.Core.GateRowsData.BetaIrreducible19ModesScalarFields2566
public import Draft.Core.GateRowsData.ScalarOrbit3x2566Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2566Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2566

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2566

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 512 92=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2566
