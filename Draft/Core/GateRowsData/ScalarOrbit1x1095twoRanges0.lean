module

public import Draft.Core.GateRowsData.AlphaIrreducible12ModesScalarFields1095
public import Draft.Core.GateRowsData.ScalarOrbit1x1095Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1095Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1095

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1095

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 640 128=true := by decide +kernel

theorem two768 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1095.values alpha1betaModesScalarFields1095.values a2 768 53=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1095
