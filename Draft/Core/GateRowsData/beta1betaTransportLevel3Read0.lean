module

public import Draft.Core.GateRowsData.alpha1betaTransportLevel2Read0
public import Draft.Core.GateRowsData.beta1betaTransfers0
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover3_44 : Covers (packedStencil 3 44).kinds (packedStencil 3 44).rules beta1betaModes.m44.bad :=
  GateSheet.Transfer.Receipt.covers (i := 1) (j := 3) (u := 157) (v := 44)
    GateSheet.beta1betaTransfers0.row44 cover1_157

end Seven.GateCore.CompactRows
