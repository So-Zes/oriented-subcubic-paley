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

theorem one2048 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2048 128=true := by decide +kernel

theorem one2176 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2176 128=true := by decide +kernel

theorem one2304 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2304 128=true := by decide +kernel

theorem one2432 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2432 128=true := by decide +kernel

theorem one2560 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2560 128=true := by decide +kernel

theorem one2688 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2688 128=true := by decide +kernel

theorem one2816 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2816 128=true := by decide +kernel

theorem one2944 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 2944 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1819
