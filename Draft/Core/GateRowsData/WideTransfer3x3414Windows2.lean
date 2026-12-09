module

public import Draft.Core.GateRowsData.SignedMode3x1794
public import Draft.Core.GateRowsData.SignedMode3x3414
public import Draft.Core.GateRowsData.WideTransfer3x3414Data
public import Draft.Core.GateRowsData.WideTransfer3x3414Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3414

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x1794.values SignedMode3x3414.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x1794.values SignedMode3x3414.values locations 2176 2=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3414
