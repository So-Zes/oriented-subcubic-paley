module

public import Draft.Core.GateRowsData.AlphaIrreducible12ModesScalarFields1099
public import Draft.Core.GateRowsData.ScalarOrbit1x1099Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1099Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1099

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1099

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem quad1024 : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a4 1024 128=true := by decide +kernel

theorem quad1152 : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a4 1152 128=true := by decide +kernel

theorem quad1280 : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a4 1280 128=true := by decide +kernel

theorem quad1408 : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a4 1408 128=true := by decide +kernel

theorem quad1536 : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a4 1536 6=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1099
