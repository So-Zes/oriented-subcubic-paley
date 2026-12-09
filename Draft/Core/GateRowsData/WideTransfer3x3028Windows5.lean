module

public import Draft.Core.GateRowsData.SignedMode3x2542
public import Draft.Core.GateRowsData.SignedMode3x3028
public import Draft.Core.GateRowsData.WideTransfer3x3028Data
public import Draft.Core.GateRowsData.WideTransfer3x3028Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3028

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w5120 : ExceptionBlocks.window image SignedMode3x2542.values SignedMode3x3028.values locations 5120 73=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3028
