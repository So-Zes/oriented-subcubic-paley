module

public import Draft.Core.GateRowsData.SignedMode3x2532
public import Draft.Core.GateRowsData.SignedMode3x3018
public import Draft.Core.GateRowsData.WideTransfer3x3018Data
public import Draft.Core.GateRowsData.WideTransfer3x3018Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3018

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w3072 : ExceptionBlocks.window image SignedMode3x2532.values SignedMode3x3018.values locations 3072 128=true := by
  decide +kernel

theorem w3200 : ExceptionBlocks.window image SignedMode3x2532.values SignedMode3x3018.values locations 3200 16=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3018
