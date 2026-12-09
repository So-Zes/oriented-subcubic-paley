module

public import Draft.Core.GateRowsData.SignedMode3x3492
public import Draft.Core.GateRowsData.SignedMode3x3978
public import Draft.Core.GateRowsData.WideTransfer3x3978Data
public import Draft.Core.GateRowsData.WideTransfer3x3978Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3978

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w4096 : ExceptionBlocks.window image SignedMode3x3492.values SignedMode3x3978.values locations 4096 128=true := by
  decide +kernel

theorem w4224 : ExceptionBlocks.window image SignedMode3x3492.values SignedMode3x3978.values locations 4224 128=true := by
  decide +kernel

theorem w4352 : ExceptionBlocks.window image SignedMode3x3492.values SignedMode3x3978.values locations 4352 128=true := by
  decide +kernel

theorem w4480 : ExceptionBlocks.window image SignedMode3x3492.values SignedMode3x3978.values locations 4480 35=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3978
