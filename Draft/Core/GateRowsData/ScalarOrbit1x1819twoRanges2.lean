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

theorem two2048 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2048 128=true := by decide +kernel

theorem two2176 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2176 128=true := by decide +kernel

theorem two2304 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2304 128=true := by decide +kernel

theorem two2432 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2432 128=true := by decide +kernel

theorem two2560 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2560 128=true := by decide +kernel

theorem two2688 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2688 128=true := by decide +kernel

theorem two2816 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2816 128=true := by decide +kernel

theorem two2944 : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a2 2944 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1819
