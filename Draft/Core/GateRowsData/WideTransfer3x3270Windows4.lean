module

public import Draft.Core.GateRowsData.SignedMode3x3244
public import Draft.Core.GateRowsData.SignedMode3x3270
public import Draft.Core.GateRowsData.WideTransfer3x3270Data
public import Draft.Core.GateRowsData.WideTransfer3x3270Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3270

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 4096 128=true := by
  decide +kernel

theorem w4224 : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 4224 128=true := by
  decide +kernel

theorem w4352 : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 4352 128=true := by
  decide +kernel

theorem w4480 : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 4480 128=true := by
  decide +kernel

theorem w4608 : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 4608 51=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3270
