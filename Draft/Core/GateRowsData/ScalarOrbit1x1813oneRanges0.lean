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

theorem one0 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1813.values alpha1betaModesScalarFields1813.values a1 640 33=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1813
