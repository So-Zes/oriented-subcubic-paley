import Draft.Core.GateRowsData.SignedMode3x1072
import Draft.Core.GateRowsData.SignedMode3x3204
import Draft.Core.GateRowsData.WideTransfer3x3204Data
import Draft.Core.GateRowsData.WideTransfer3x3204Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3204

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w1024 : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 1024 128=true := by
  decide +kernel

theorem w1152 : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 1152 128=true := by
  decide +kernel

theorem w1280 : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 1280 128=true := by
  decide +kernel

theorem w1408 : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 1408 128=true := by
  decide +kernel

theorem w1536 : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 1536 123=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3204
