module

public import Draft.Core.GateRowsData.SignedMode3x2550
public import Draft.Core.GateRowsData.SignedMode3x3010
public import Draft.Core.GateRowsData.WideTransfer3x3010Data
public import Draft.Core.GateRowsData.WideTransfer3x3010Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3010

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w8192 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 8192 1=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3010
