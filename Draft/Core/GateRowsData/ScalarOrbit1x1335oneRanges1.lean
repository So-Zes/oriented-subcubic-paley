module

public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1335
public import Draft.Core.GateRowsData.ScalarOrbit1x1335Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1335Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1335

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1335

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1280 128=true := by decide +kernel

theorem one1408 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1408 128=true := by decide +kernel

theorem one1536 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1536 128=true := by decide +kernel

theorem one1664 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1335.values alpha1betaModesScalarFields1335.values a1 1664 71=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1335
