import Draft.Core.GateRowsData.SignedMode3x1162
import Draft.Core.GateRowsData.SignedMode3x5374
import Draft.Core.GateRowsData.WideTransfer3x5374Data
import Draft.Core.GateRowsData.WideTransfer3x5374Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5374

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x1162.values SignedMode3x5374.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x1162.values SignedMode3x5374.values locations 2176 128=true := by
  decide +kernel

theorem w2304 : ExceptionBlocks.window image SignedMode3x1162.values SignedMode3x5374.values locations 2304 75=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5374
