module

public import Draft.Core.GateRowsData.BetaIrreducible10ModesScalarFields2550
public import Draft.Core.GateRowsData.ScalarOrbit3x2550Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2550Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2550

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2550

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one2048 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2048 128=true := by decide +kernel

theorem one2176 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2176 128=true := by decide +kernel

theorem one2304 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2304 128=true := by decide +kernel

theorem one2432 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2432 128=true := by decide +kernel

theorem one2560 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2560 128=true := by decide +kernel

theorem one2688 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2688 128=true := by decide +kernel

theorem one2816 : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields2550.values beta1betaModesScalarFields2550.values a1 2816 9=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2550
