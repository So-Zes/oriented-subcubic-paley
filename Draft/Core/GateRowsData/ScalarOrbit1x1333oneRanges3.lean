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

theorem one3072 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3072 128=true := by decide +kernel

theorem one3200 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3200 128=true := by decide +kernel

theorem one3328 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3328 128=true := by decide +kernel

theorem one3456 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3456 128=true := by decide +kernel

theorem one3584 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3584 128=true := by decide +kernel

theorem one3712 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3712 128=true := by decide +kernel

theorem one3840 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 3840 40=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1333
