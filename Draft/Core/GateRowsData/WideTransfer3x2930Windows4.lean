module

public import Draft.Core.GateRowsData.SignedMode1x1099
public import Draft.Core.GateRowsData.SignedMode3x2930
public import Draft.Core.GateRowsData.WideTransfer3x2930Data
public import Draft.Core.GateRowsData.WideTransfer3x2930Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x2930

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode1x1099.values SignedMode3x2930.values locations 4096 128=true := by
  decide +kernel

theorem w4224 : ExceptionBlocks.window image SignedMode1x1099.values SignedMode3x2930.values locations 4224 128=true := by
  decide +kernel

theorem w4352 : ExceptionBlocks.window image SignedMode1x1099.values SignedMode3x2930.values locations 4352 128=true := by
  decide +kernel

theorem w4480 : ExceptionBlocks.window image SignedMode1x1099.values SignedMode3x2930.values locations 4480 128=true := by
  decide +kernel

theorem w4608 : ExceptionBlocks.window image SignedMode1x1099.values SignedMode3x2930.values locations 4608 12=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x2930
