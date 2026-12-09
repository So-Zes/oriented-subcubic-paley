module

public import Draft.Core.GateRowsData.SignedMode1x1795
public import Draft.Core.GateRowsData.SignedMode3x5140
public import Draft.Core.GateRowsData.WideTransfer3x5140Data
public import Draft.Core.GateRowsData.WideTransfer3x5140Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5140

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode1x1795.values SignedMode3x5140.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode1x1795.values SignedMode3x5140.values locations 2176 41=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5140
