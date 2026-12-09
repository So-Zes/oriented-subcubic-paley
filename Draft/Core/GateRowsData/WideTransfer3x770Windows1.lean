module

public import Draft.Core.GateRowsData.SignedMode1x373
public import Draft.Core.GateRowsData.SignedMode3x770
public import Draft.Core.GateRowsData.WideTransfer3x770Data
public import Draft.Core.GateRowsData.WideTransfer3x770Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x770

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w48 : ExceptionBlocks.window image SignedMode1x373.values SignedMode3x770.values locations 48 24=true := by
  decide +kernel

theorem w72 : ExceptionBlocks.window image SignedMode1x373.values SignedMode3x770.values locations 72 6=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x770
