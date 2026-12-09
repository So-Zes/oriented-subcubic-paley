module

public import Draft.Core.GateRowsData.BetaIrreducible0ModesScalarFields3510
public import Draft.Core.GateRowsData.ScalarOrbit3x3510Data
public import Draft.Core.GateRowsData.ScalarOrbit3x3510Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields3510

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3510

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four BetaIrreducible0ModesScalarFields3510.values beta1betaModesScalarFields3510.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four BetaIrreducible0ModesScalarFields3510.values beta1betaModesScalarFields3510.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four BetaIrreducible0ModesScalarFields3510.values beta1betaModesScalarFields3510.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four BetaIrreducible0ModesScalarFields3510.values beta1betaModesScalarFields3510.values a4 1408 4=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3510
