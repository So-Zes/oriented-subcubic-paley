module

public import Draft.Core.GateRowsData.AlphaIrreducible17ModesScalarFields1813
public import Draft.Core.GateRowsData.ScalarOrbit1x1813Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1813Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1813

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1813

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two0 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 0 128=true := by decide +kernel

theorem two128 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 128 128=true := by decide +kernel

theorem two256 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 256 128=true := by decide +kernel

theorem two384 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 384 128=true := by decide +kernel

theorem two512 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 512 128=true := by decide +kernel

theorem two640 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a2 640 33=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1813
