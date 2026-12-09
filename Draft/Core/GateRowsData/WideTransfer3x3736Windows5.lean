module

public import Draft.Core.GateRowsData.SignedMode3x2790
public import Draft.Core.GateRowsData.SignedMode3x3736
public import Draft.Core.GateRowsData.WideTransfer3x3736Data
public import Draft.Core.GateRowsData.WideTransfer3x3736Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3736

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w5120 : ExceptionBlocks.window image SignedMode3x2790.values SignedMode3x3736.values locations 5120 124=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3736
