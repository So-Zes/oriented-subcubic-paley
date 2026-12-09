module

public import Draft.Core.GateRowsData.SignedMode3x2784
public import Draft.Core.GateRowsData.SignedMode3x3730
public import Draft.Core.GateRowsData.WideTransfer3x3730Data
public import Draft.Core.GateRowsData.WideTransfer3x3730Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3730

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w1024 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1024 128=true := by
  decide +kernel

theorem w1152 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1152 128=true := by
  decide +kernel

theorem w1280 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1280 128=true := by
  decide +kernel

theorem w1408 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1408 128=true := by
  decide +kernel

theorem w1536 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1536 128=true := by
  decide +kernel

theorem w1664 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1664 128=true := by
  decide +kernel

theorem w1792 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1792 128=true := by
  decide +kernel

theorem w1920 : ExceptionBlocks.window image SignedMode3x2784.values SignedMode3x3730.values locations 1920 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3730
