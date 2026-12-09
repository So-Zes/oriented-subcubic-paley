module

public import Draft.Core.GateRowsData.ScalarOrbit3x1170Join
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts18

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1170 : Scalars.Receipt GateBits.models[3]! 1170 beta1betaModes.m1170.bad :=
  ScalarOrbit3x1170.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible3Book.complete1170

end Seven.GateSheet.BetaScalarReceipts18
