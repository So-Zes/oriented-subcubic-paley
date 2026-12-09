module

public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1333
public import Draft.Core.GateRowsData.ScalarOrbit1x1333Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1333Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1333

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1333

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1152 128=true := by decide +kernel

theorem two1280 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1280 128=true := by decide +kernel

theorem two1408 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1408 128=true := by decide +kernel

theorem two1536 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1536 128=true := by decide +kernel

theorem two1664 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1664 128=true := by decide +kernel

theorem two1792 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1792 128=true := by decide +kernel

theorem two1920 : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 1920 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1333
