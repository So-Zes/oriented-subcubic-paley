module

public import Draft.Core.GateRowsData.BetaIrreducible25ModesScalarFields1084
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1084Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1084

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1084

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one2048 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2048 128=true := by decide +kernel

theorem one2176 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2176 128=true := by decide +kernel

theorem one2304 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2304 128=true := by decide +kernel

theorem one2432 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2432 128=true := by decide +kernel

theorem one2560 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2560 128=true := by decide +kernel

theorem one2688 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2688 128=true := by decide +kernel

theorem one2816 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2816 128=true := by decide +kernel

theorem one2944 : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 2944 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1084
