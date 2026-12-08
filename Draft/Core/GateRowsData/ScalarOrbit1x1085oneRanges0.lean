import Draft.Core.GateRowsData.AlphaIrreducible11ModesScalarFields1085
import Draft.Core.GateRowsData.ScalarOrbit1x1085Data
import Draft.Core.GateRowsData.ScalarOrbit1x1085Locations
import Draft.Core.GateRowsData.alpha1betaModesScalarFields1085

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1085

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 640 3=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1085
