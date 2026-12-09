module

public import Draft.Core.GateRowsData.BetaIrreducible11ModesScalarFields2532
public import Draft.Core.GateRowsData.ScalarOrbit3x2532Data
public import Draft.Core.GateRowsData.ScalarOrbit3x2532Locations
public import Draft.Core.GateRowsData.beta1betaModesScalarFields2532

@[expose] public section

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x2532

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem two1024 : ExceptionBlocks.window twice BetaIrreducible11ModesScalarFields2532.values beta1betaModesScalarFields2532.values a2 1024 112=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x2532
