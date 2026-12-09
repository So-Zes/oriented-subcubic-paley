module

public import Draft.Core.GateRowsData.ScalarOrbit3x3492Join
public import Draft.Core.GateRowsData.BetaIrreducible2Book
public import Draft.Core.GateRowsData.BetaIrreducible2Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts70

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3492 : Scalars.Receipt GateBits.models[3]! 3492 beta1betaModes.m3492.bad :=
  ScalarOrbit3x3492.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible2Book.complete3492

end Seven.GateSheet.BetaScalarReceipts70
