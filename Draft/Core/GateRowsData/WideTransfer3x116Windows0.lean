module

public import Draft.Core.GateRowsData.SignedMode1x879
public import Draft.Core.GateRowsData.SignedMode3x116
public import Draft.Core.GateRowsData.WideTransfer3x116Data
public import Draft.Core.GateRowsData.WideTransfer3x116Locations

@[expose] public section

/-! # Consecutive windows of the physical exceptional boundary -/

namespace Seven.GateSheet.WideTransfer3x116

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem w0 : ExceptionBlocks.window image SignedMode1x879.values SignedMode3x116.values locations 0 24=true := by
  decide +kernel

theorem w24 : ExceptionBlocks.window image SignedMode1x879.values SignedMode3x116.values locations 24 24=true := by
  decide +kernel

end Seven.GateSheet.WideTransfer3x116
