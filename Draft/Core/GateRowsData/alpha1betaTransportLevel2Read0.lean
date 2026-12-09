module

public import Draft.Core.GateRowsData.Compact0Level1Part0
public import Draft.Core.GateRowsData.alpha1betaTransfers0
public import Draft.Core.GateRowsData.alpha1betaTransfers1
public import Draft.Core.GateTransferReading

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_68 : Covers (packedStencil 1 68).kinds (packedStencil 1 68).rules alpha1betaModes.m68.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 399) (v := 68)
    GateSheet.alpha1betaTransfers0.row68 cover0_399

theorem cover1_70 : Covers (packedStencil 1 70).kinds (packedStencil 1 70).rules alpha1betaModes.m70.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 393) (v := 70)
    GateSheet.alpha1betaTransfers0.row70 cover0_393

theorem cover1_76 : Covers (packedStencil 1 76).kinds (packedStencil 1 76).rules alpha1betaModes.m76.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 471) (v := 76)
    GateSheet.alpha1betaTransfers0.row76 cover0_471

theorem cover1_157 : Covers (packedStencil 1 157).kinds (packedStencil 1 157).rules alpha1betaModes.m157.bad :=
  GateSheet.Transfer.Receipt.covers (i := 0) (j := 1) (u := 472) (v := 157)
    GateSheet.alpha1betaTransfers1.row157 cover0_472

end Seven.GateCore.CompactRows
