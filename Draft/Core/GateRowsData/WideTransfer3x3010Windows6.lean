module

public import Draft.Core.GateRowsData.SignedMode3x2550
public import Draft.Core.GateRowsData.SignedMode3x3010
public import Draft.Core.GateRowsData.WideTransfer3x3010Data
public import Draft.Core.GateRowsData.WideTransfer3x3010Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3010

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w6144 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6144 128=true := by
  decide +kernel

theorem w6272 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6272 128=true := by
  decide +kernel

theorem w6400 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6400 128=true := by
  decide +kernel

theorem w6528 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6528 128=true := by
  decide +kernel

theorem w6656 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6656 128=true := by
  decide +kernel

theorem w6784 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6784 128=true := by
  decide +kernel

theorem w6912 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 6912 128=true := by
  decide +kernel

theorem w7040 : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 7040 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3010
