import Draft.Core.GateRowsData.SignedMode3x3088
import Draft.Core.GateRowsData.SignedMode3x4734
import Draft.Core.GateRowsData.WideTransfer3x4734Data
import Draft.Core.GateRowsData.WideTransfer3x4734Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x4734

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x3088.values SignedMode3x4734.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x3088.values SignedMode3x4734.values locations 2176 2=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x4734
