module

public import Draft.Core.GateRowsData.SignedMode3x2622
public import Draft.Core.GateRowsData.SignedMode3x5188
public import Draft.Core.GateRowsData.WideTransfer3x5188Data
public import Draft.Core.GateRowsData.WideTransfer3x5188Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5188

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x2622.values SignedMode3x5188.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x2622.values SignedMode3x5188.values locations 2176 122=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5188
