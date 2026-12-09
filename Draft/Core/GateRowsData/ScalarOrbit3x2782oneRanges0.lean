module

public import Draft.Core.GateRowsData.BetaIrreducible18ModesScalarFields2782
public import Draft.Core.GateRowsData.ScalarOrbit3x2782Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2782Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2782

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2782

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 640 85=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2782
