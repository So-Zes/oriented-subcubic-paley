module

public import Draft.Core.GateRowsData.AlphaIrreducible12ModesScalarFields1093
public import Draft.Core.GateRowsData.ScalarOrbit1x1093Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1093Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1093

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1093

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two3072 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3072 128=true := by decide +kernel

theorem two3200 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3200 128=true := by decide +kernel

theorem two3328 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3328 128=true := by decide +kernel

theorem two3456 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3456 128=true := by decide +kernel

theorem two3584 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3584 128=true := by decide +kernel

theorem two3712 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1093.values alpha1betaModesScalarFields1093.values a2 3712 56=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1093
