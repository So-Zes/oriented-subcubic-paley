module

public import Draft.Core.GateRowsData.SignedMode3x1170
public import Draft.Core.GateRowsData.SignedMode3x5356
public import Draft.Core.GateRowsData.WideTransfer3x5356Data
public import Draft.Core.GateRowsData.WideTransfer3x5356Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5356

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4096 128=true := by
  decide +kernel

theorem w4224 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4224 128=true := by
  decide +kernel

theorem w4352 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4352 128=true := by
  decide +kernel

theorem w4480 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4480 128=true := by
  decide +kernel

theorem w4608 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4608 128=true := by
  decide +kernel

theorem w4736 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4736 128=true := by
  decide +kernel

theorem w4864 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4864 128=true := by
  decide +kernel

theorem w4992 : ExceptionBlocks.window image SignedMode3x1170.values SignedMode3x5356.values locations 4992 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5356
