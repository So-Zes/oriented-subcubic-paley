module

public import Draft.Core.GateRowsData.AlphaIrreducible17ModesScalarFields1819
public import Draft.Core.GateRowsData.ScalarOrbit1x1819Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1819Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1819

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1819

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two3072 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3072 128=true := by decide +kernel

theorem two3200 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3200 128=true := by decide +kernel

theorem two3328 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3328 128=true := by decide +kernel

theorem two3456 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3456 128=true := by decide +kernel

theorem two3584 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3584 128=true := by decide +kernel

theorem two3712 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 3712 102=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1819
