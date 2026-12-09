module

public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1325
public import Draft.Core.GateRowsData.ScalarOrbit1x1325Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1325Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1325

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1325

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 384 128=true := by decide +kernel

theorem quad512 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 512 128=true := by decide +kernel

theorem quad640 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1325.values alpha1betaModesScalarFields1325.values a4 640 113=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1325
