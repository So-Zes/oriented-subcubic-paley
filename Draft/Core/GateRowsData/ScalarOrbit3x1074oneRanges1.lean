module

public import Draft.Core.GateRowsData.BetaIrreducible12ModesScalarFields1074
public import Draft.Core.GateRowsData.ScalarOrbit3x1074Data
public import Draft.Core.GateRowsData.ScalarOrbit3x1074Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields1074

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1074

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one1024 : ExceptionBlocks.window id BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a1 1024 128=true := by decide +kernel

theorem one1152 : ExceptionBlocks.window id BetaIrreducible12ModesScalarFields1074.values beta1betaModesScalarFields1074.values a1 1152 92=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1074
