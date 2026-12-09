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

theorem quad3072 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3072 128=true := by decide +kernel

theorem quad3200 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3200 128=true := by decide +kernel

theorem quad3328 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3328 128=true := by decide +kernel

theorem quad3456 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3456 128=true := by decide +kernel

theorem quad3584 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3584 128=true := by decide +kernel

theorem quad3712 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3712 128=true := by decide +kernel

theorem quad3840 : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 3840 40=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1333
