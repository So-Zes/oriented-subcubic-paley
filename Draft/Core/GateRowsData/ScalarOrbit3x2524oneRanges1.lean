module

public import Draft.Core.GateRowsData.BetaIrreducible27ModesScalarFields2524
public import Draft.Core.GateRowsData.ScalarOrbit3x2524Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2524Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2524

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2524

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1280 128=true := by decide +kernel

theorem one1408 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1408 128=true := by decide +kernel

theorem one1536 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1536 128=true := by decide +kernel

theorem one1664 : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields2524.values beta1betaModesScalarFields2524.values a1 1664 45=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2524
