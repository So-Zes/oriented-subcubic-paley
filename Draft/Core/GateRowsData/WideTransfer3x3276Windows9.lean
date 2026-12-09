module

public import Draft.Core.GateRowsData.SignedMode3x3250
public import Draft.Core.GateRowsData.SignedMode3x3276
public import Draft.Core.GateRowsData.WideTransfer3x3276Data
public import Draft.Core.GateRowsData.WideTransfer3x3276Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3276

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w9216 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9216 128=true := by
  decide +kernel

theorem w9344 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9344 128=true := by
  decide +kernel

theorem w9472 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9472 128=true := by
  decide +kernel

theorem w9600 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9600 128=true := by
  decide +kernel

theorem w9728 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9728 128=true := by
  decide +kernel

theorem w9856 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9856 128=true := by
  decide +kernel

theorem w9984 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 9984 128=true := by
  decide +kernel

theorem w10112 : ExceptionBlocks.window image SignedMode3x3250.values SignedMode3x3276.values locations 10112 128=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3276
