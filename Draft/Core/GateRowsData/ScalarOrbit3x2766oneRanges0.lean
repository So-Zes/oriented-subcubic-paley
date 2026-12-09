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

theorem one0 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 384 121=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2766
