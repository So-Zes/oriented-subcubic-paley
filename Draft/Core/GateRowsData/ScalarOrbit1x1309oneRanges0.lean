module

public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1309
public import Draft.Core.GateRowsData.ScalarOrbit1x1309Data
public import Draft.Core.GateRowsData.ScalarOrbit1x1309Locations
public import Draft.Core.GateRowsData.alpha1betaModesScalarFields1309

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1309

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 640 128=true := by decide +kernel

theorem one768 : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1309.values alpha1betaModesScalarFields1309.values a1 768 58=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1309
