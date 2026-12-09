module

public import Draft.Core.GateRowsData.AlphaIrreducible11ModesScalarFields1067
public import Draft.Core.GateRowsData.ScalarOrbit1x1067Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1067Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1067

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1067

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad0 : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a4 0 128=true := by decide +kernel

theorem quad128 : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a4 128 128=true := by decide +kernel

theorem quad256 : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a4 256 128=true := by decide +kernel

theorem quad384 : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a4 384 123=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1067
