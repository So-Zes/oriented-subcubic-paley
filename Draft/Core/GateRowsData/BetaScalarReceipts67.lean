module

public import Draft.Core.GateRowsData.ScalarOrbit3x3330Join
public import Draft.Core.GateRowsData.BetaIrreducible2Book
public import Draft.Core.GateRowsData.BetaIrreducible2Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts67

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3330 : Scalars.Receipt GateBits.models[3]! 3330 beta1betaModes.m3330.bad :=
  ScalarOrbit3x3330.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible2Book.complete3330

end Seven.GateSheet.BetaScalarReceipts67
