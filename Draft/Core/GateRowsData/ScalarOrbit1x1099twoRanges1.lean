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

theorem two1024 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a2 1024 128=true := by decide +kernel

theorem two1152 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a2 1152 128=true := by decide +kernel

theorem two1280 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a2 1280 128=true := by decide +kernel

theorem two1408 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a2 1408 128=true := by decide +kernel

theorem two1536 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1099.values alpha1betaModesScalarFields1099.values a2 1536 6=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1099
