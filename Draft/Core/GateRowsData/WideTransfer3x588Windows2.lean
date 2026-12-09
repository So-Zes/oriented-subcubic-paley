module

public import Draft.Core.GateRowsData.SignedMode1x1325
public import Draft.Core.GateRowsData.SignedMode3x588
public import Draft.Core.GateRowsData.WideTransfer3x588Data
public import Draft.Core.GateRowsData.WideTransfer3x588Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x588

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode1x1325.values SignedMode3x588.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode1x1325.values SignedMode3x588.values locations 2176 47=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x588
