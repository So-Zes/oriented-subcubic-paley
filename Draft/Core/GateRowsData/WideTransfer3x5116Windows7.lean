module

public import Draft.Core.GateRowsData.SignedMode1x1819
public import Draft.Core.GateRowsData.SignedMode3x5116
public import Draft.Core.GateRowsData.WideTransfer3x5116Data
public import Draft.Core.GateRowsData.WideTransfer3x5116Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x5116

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w7168 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7168 128=true := by
  decide +kernel

theorem w7296 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7296 128=true := by
  decide +kernel

theorem w7424 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7424 128=true := by
  decide +kernel

theorem w7552 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7552 128=true := by
  decide +kernel

theorem w7680 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7680 128=true := by
  decide +kernel

theorem w7808 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7808 128=true := by
  decide +kernel

theorem w7936 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 7936 128=true := by
  decide +kernel

theorem w8064 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8064 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5116
