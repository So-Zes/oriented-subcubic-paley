import Draft.Core.GateRowsData.BetaIrreducible9ModesScalarFields1146
import Draft.Core.GateRowsData.ScalarOrbit3x1146Data
import Draft.Core.GateRowsData.ScalarOrbit3x1146Locations
import Draft.Core.GateRowsData.beta1betaModesScalarFields1146

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit3x1146

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 640 50=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit3x1146
