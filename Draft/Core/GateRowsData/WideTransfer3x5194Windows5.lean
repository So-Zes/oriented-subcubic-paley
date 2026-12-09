module

public import Draft.Core.GateRowsData.SignedMode3x2628
public import Draft.Core.GateRowsData.SignedMode3x5194
public import Draft.Core.GateRowsData.WideTransfer3x5194Data
public import Draft.Core.GateRowsData.WideTransfer3x5194Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5194

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w5120 : ExceptionBlocks.window image SignedMode3x2628.values SignedMode3x5194.values locations 5120 127=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5194
