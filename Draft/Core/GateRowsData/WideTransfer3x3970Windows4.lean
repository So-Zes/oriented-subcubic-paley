import Draft.Core.GateRowsData.SignedMode3x3510
import Draft.Core.GateRowsData.SignedMode3x3970
import Draft.Core.GateRowsData.WideTransfer3x3970Data
import Draft.Core.GateRowsData.WideTransfer3x3970Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3970

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode3x3510.values SignedMode3x3970.values locations 4096 8=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3970
