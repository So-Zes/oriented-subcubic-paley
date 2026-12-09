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

theorem one0 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1075.values alpha1betaModesScalarFields1075.values a1 512 105=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1075
