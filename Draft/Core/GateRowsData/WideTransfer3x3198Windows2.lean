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

theorem w2048 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2176 128=true := by
  decide +kernel

theorem w2304 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2304 128=true := by
  decide +kernel

theorem w2432 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2432 128=true := by
  decide +kernel

theorem w2560 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2560 128=true := by
  decide +kernel

theorem w2688 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2688 128=true := by
  decide +kernel

theorem w2816 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2816 128=true := by
  decide +kernel

theorem w2944 : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 2944 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3198
