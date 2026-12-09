module

public import Draft.Core.GateRowsData.AlphaIrreducible11ModesScalarFields1090
public import Draft.Core.GateRowsData.ScalarOrbit1x1090Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1090Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1090

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1090

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1090.values alpha1betaModesScalarFields1090.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1090.values alpha1betaModesScalarFields1090.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1090.values alpha1betaModesScalarFields1090.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1090.values alpha1betaModesScalarFields1090.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1090.values alpha1betaModesScalarFields1090.values a2 512 61=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1090
