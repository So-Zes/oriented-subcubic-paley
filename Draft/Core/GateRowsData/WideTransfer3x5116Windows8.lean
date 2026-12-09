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

theorem w8192 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8192 128=true := by
  decide +kernel

theorem w8320 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8320 128=true := by
  decide +kernel

theorem w8448 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8448 128=true := by
  decide +kernel

theorem w8576 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8576 128=true := by
  decide +kernel

theorem w8704 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8704 128=true := by
  decide +kernel

theorem w8832 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8832 128=true := by
  decide +kernel

theorem w8960 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 8960 128=true := by
  decide +kernel

theorem w9088 : ExceptionBlocks.window image SignedMode1x1819.values SignedMode3x5116.values locations 9088 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x5116
