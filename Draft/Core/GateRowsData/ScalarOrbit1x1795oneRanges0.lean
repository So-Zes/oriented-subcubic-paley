import Draft.Core.GateRowsData.AlphaIrreducible17ModesScalarFields1795
import Draft.Core.GateRowsData.ScalarOrbit1x1795Data
import Draft.Core.GateRowsData.ScalarOrbit1x1795Locations
import Draft.Core.GateRowsData.alpha1betaModesScalarFields1795

/-! # Certifying consecutive physical scalar images -/

namespace Seven.GateSheet.ScalarOrbit1x1795

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem one0 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 0 128=true := by decide +kernel

theorem one128 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 128 128=true := by decide +kernel

theorem one256 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 256 128=true := by decide +kernel

theorem one384 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 384 128=true := by decide +kernel

theorem one512 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 512 128=true := by decide +kernel

theorem one640 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 640 128=true := by decide +kernel

theorem one768 : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 768 37=true := by decide +kernel

end Seven.GateSheet.ScalarOrbit1x1795
