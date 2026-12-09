module

public import Draft.Core.GateRowsData.AlphaIrreducible11ModesScalarFields1075
public import Draft.Core.GateRowsData.ScalarOrbit1x1075Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1075Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1075

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1075

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a2 512 105=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1075
