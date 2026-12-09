module

public import Draft.Core.GateRowsData.SignedMode3x2574
public import Draft.Core.GateRowsData.SignedMode3x3008
public import Draft.Core.GateRowsData.WideTransfer3x3008Data
public import Draft.Core.GateRowsData.WideTransfer3x3008Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3008

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w2048 : ExceptionBlocks.window image SignedMode3x2574.values SignedMode3x3008.values locations 2048 128=true := by
  decide +kernel

theorem w2176 : ExceptionBlocks.window image SignedMode3x2574.values SignedMode3x3008.values locations 2176 128=true := by
  decide +kernel

theorem w2304 : ExceptionBlocks.window image SignedMode3x2574.values SignedMode3x3008.values locations 2304 128=true := by
  decide +kernel

theorem w2432 : ExceptionBlocks.window image SignedMode3x2574.values SignedMode3x3008.values locations 2432 121=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3008
