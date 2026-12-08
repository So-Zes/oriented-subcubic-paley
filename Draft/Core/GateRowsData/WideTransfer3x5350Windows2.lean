import Draft.Core.GateRowsData.SignedMode3x1164
import Draft.Core.GateRowsData.SignedMode3x5350
import Draft.Core.GateRowsData.WideTransfer3x5350Data
import Draft.Core.GateRowsData.WideTransfer3x5350Locations

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5350

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2176 128=true := by
  decide +kernel

theorem w2304 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2304 128=true := by
  decide +kernel

theorem w2432 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2432 128=true := by
  decide +kernel

theorem w2560 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2560 128=true := by
  decide +kernel

theorem w2688 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2688 128=true := by
  decide +kernel

theorem w2816 : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 2816 109=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5350
