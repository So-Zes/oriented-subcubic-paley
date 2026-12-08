import Draft.Core.GateRowsData.SignedMode3x3348
import Draft.Core.GateRowsData.SignedMode3x5428
import Draft.Core.GateRowsData.WideTransfer3x5428Data
import Draft.Core.GateRowsData.WideTransfer3x5428Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5428

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode3x3348.values SignedMode3x5428.values locations 4096 56=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5428
