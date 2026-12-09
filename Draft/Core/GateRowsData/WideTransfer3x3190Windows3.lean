module

public import Draft.Core.GateRowsData.SignedMode3x1084
public import Draft.Core.GateRowsData.SignedMode3x3190
public import Draft.Core.GateRowsData.WideTransfer3x3190Data
public import Draft.Core.GateRowsData.WideTransfer3x3190Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3190

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w3072 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3072 128=true := by
  decide +kernel

theorem w3200 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3200 128=true := by
  decide +kernel

theorem w3328 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3328 128=true := by
  decide +kernel

theorem w3456 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3456 128=true := by
  decide +kernel

theorem w3584 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3584 128=true := by
  decide +kernel

theorem w3712 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3712 128=true := by
  decide +kernel

theorem w3840 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3840 128=true := by
  decide +kernel

theorem w3968 : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 3968 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3190
