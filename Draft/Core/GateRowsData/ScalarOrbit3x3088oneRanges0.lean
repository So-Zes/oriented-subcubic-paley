import Draft.Core.GateRowsData.BetaIrreducible20ModesScalarFields3088
import Draft.Core.GateRowsData.ScalarOrbit3x3088Data
import Draft.Core.GateRowsData.ScalarOrbit3x3088Locations
import Draft.Core.GateRowsData.beta1betaModesScalarFields3088

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x3088

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 640 90=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x3088
