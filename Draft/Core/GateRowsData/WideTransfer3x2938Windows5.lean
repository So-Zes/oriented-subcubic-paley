module

public import Draft.Core.GateRowsData.SignedMode1x1091
public import Draft.Core.GateRowsData.SignedMode3x2938
public import Draft.Core.GateRowsData.WideTransfer3x2938Data
public import Draft.Core.GateRowsData.WideTransfer3x2938Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x2938

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w5120 : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x2938.values locations 5120 128=true := by
  decide +kernel

theorem w5248 : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x2938.values locations 5248 128=true := by
  decide +kernel

theorem w5376 : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x2938.values locations 5376 128=true := by
  decide +kernel

theorem w5504 : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x2938.values locations 5504 128=true := by
  decide +kernel

theorem w5632 : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x2938.values locations 5632 5=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x2938
