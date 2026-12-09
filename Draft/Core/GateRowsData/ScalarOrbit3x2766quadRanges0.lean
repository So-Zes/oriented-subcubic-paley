module

public import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields2766
public import Draft.Core.GateRowsData.ScalarOrbit3x2766Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2766Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2766

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2766

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a4 384 121=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2766
