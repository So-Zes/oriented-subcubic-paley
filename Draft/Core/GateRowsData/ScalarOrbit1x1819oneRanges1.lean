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

theorem one1024 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1152 128=true := by decide +kernel

theorem one1280 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1280 128=true := by decide +kernel

theorem one1408 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1408 128=true := by decide +kernel

theorem one1536 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1536 128=true := by decide +kernel

theorem one1664 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1664 128=true := by decide +kernel

theorem one1792 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1792 128=true := by decide +kernel

theorem one1920 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1819.values alpha1betaModesScalarFields1819.values a1 1920 128=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1819
