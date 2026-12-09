module

public import Draft.Core.GateRowsData.SignedMode3x1066
public import Draft.Core.GateRowsData.SignedMode3x3198
public import Draft.Core.GateRowsData.WideTransfer3x3198Data
public import Draft.Core.GateRowsData.WideTransfer3x3198Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3198

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w5120 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5120 128=true := by
  decide +kernel

theorem w5248 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5248 128=true := by
  decide +kernel

theorem w5376 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5376 128=true := by
  decide +kernel

theorem w5504 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5504 128=true := by
  decide +kernel

theorem w5632 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5632 128=true := by
  decide +kernel

theorem w5760 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5760 128=true := by
  decide +kernel

theorem w5888 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 5888 128=true := by
  decide +kernel

theorem w6016 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 6016 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3198
