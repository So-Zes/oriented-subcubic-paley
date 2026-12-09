module

public import Draft.Core.GateRowsData.SignedMode1x1333
public import Draft.Core.GateRowsData.SignedMode3x3658
public import Draft.Core.GateRowsData.WideTransfer3x3658Data
public import Draft.Core.GateRowsData.WideTransfer3x3658Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x3658

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w10240 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10240 128=true := by
  decide +kernel

theorem w10368 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10368 128=true := by
  decide +kernel

theorem w10496 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10496 128=true := by
  decide +kernel

theorem w10624 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10624 128=true := by
  decide +kernel

theorem w10752 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10752 128=true := by
  decide +kernel

theorem w10880 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 10880 128=true := by
  decide +kernel

theorem w11008 : ExceptionBlocks.window image SignedMode1x1333.values SignedMode3x3658.values locations 11008 56=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x3658
