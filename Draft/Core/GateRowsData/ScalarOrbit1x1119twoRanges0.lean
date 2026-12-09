module

public import Draft.Core.GateRowsData.AlphaIrreducible12ModesScalarFields1119
public import Draft.Core.GateRowsData.ScalarOrbit1x1119Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1119Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1119

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1119

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 640 128=true := by decide +kernel

theorem two768 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 768 128=true := by decide +kernel

theorem two896 : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 896 34=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1119
