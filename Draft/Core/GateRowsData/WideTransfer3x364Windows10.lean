module

public import Draft.Core.GateRowsData.SignedMode1x1093
public import Draft.Core.GateRowsData.SignedMode3x364
public import Draft.Core.GateRowsData.WideTransfer3x364Data
public import Draft.Core.GateRowsData.WideTransfer3x364Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x364

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w10240 : ExceptionBlocks.window image SignedMode1x1093.values SignedMode3x364.values locations 10240 128=true := by
  decide +kernel

theorem w10368 : ExceptionBlocks.window image SignedMode1x1093.values SignedMode3x364.values locations 10368 128=true := by
  decide +kernel

theorem w10496 : ExceptionBlocks.window image SignedMode1x1093.values SignedMode3x364.values locations 10496 128=true := by
  decide +kernel

theorem w10624 : ExceptionBlocks.window image SignedMode1x1093.values SignedMode3x364.values locations 10624 110=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x364
