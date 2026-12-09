module

public import Draft.Core.GateRowsData.SignedMode3x1544
public import Draft.Core.GateRowsData.SignedMode3x2730
public import Draft.Core.GateRowsData.WideTransfer3x2730Data
public import Draft.Core.GateRowsData.WideTransfer3x2730Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x2730

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w48 : ExceptionBlocks.window image SignedMode3x1544.values SignedMode3x2730.values locations 48 24=true := by
  decide +kernel

theorem w72 : ExceptionBlocks.window image SignedMode3x1544.values SignedMode3x2730.values locations 72 3=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x2730
