module

public import Draft.Core.GateRowsData.SignedMode1x1095
public import Draft.Core.GateRowsData.SignedMode3x2974
public import Draft.Core.GateRowsData.WideTransfer3x2974Data
public import Draft.Core.GateRowsData.WideTransfer3x2974Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x2974

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode1x1095.values SignedMode3x2974.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode1x1095.values SignedMode3x2974.values locations 2176 128=true := by
  decide +kernel

theorem w2304 : ExceptionBlocks.window image SignedMode1x1095.values SignedMode3x2974.values locations 2304 105=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x2974
